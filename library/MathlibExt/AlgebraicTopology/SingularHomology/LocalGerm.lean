/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SingularHomology.Local
public import Mathlib.Topology.IsLocalHomeomorph

/-!
# Local homology transport on individual sheets

A covering projection need not send the punctured source to the punctured target. Restrict
to a single sheet before using excision. The resulting map does not depend on the sheet.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1, p. 126,
  and §3.3, p. 234, preceding Proposition 3.25. Page numbers here are those of that edition.
-/

public noncomputable section

open CategoryTheory Topology Set Filter
open scoped Topology

universe u

namespace AlgebraicTopology.LocalHomologyGerm

variable (G : AddCommGrpCat.{u}) (n : ℕ) {X Y Z : TopCat.{u}}

private abbrev H (X : TopCat.{u}) (x : X) := localSingularHomology G n X x

-- Endpoints are explicit so maps which agree only at the marked point have the same type.
private def leg (f : X ⟶ Y) (hf : IsOpenEmbedding f) (x : X) (y : Y) (h : f x = y)
    (hy : IsClosed ({y} : Set Y)) : H G n X x ≅ H G n Y y := by
  subst y
  let m := (relativeSingularHomologyFunctor _ G n).map
    (puncturedPairMap f x fun _ => hf.injective.ne)
  have := isIso_localSingularHomologyMap_of_isOpenEmbedding G n f hf x hy
  exact asIso m

private lemma leg_comp (f : X ⟶ Y) (g : Y ⟶ Z) (hf : IsOpenEmbedding f) (hg : IsOpenEmbedding g)
    {x : X} {y : Y} {z : Z} (h : f x = y) (k : g y = z)
    (hy : IsClosed ({y} : Set Y)) (hz : IsClosed ({z} : Set Z)) :
    leg G n f hf x y h hy ≪≫ leg G n g hg y z k hz =
      leg G n (f ≫ g) (hg.comp hf) x z ((congrArg g h).trans k) hz := by
  subst y; subst z; apply Iso.ext
  change (relativeSingularHomologyFunctor _ G n).map _ ≫
    (relativeSingularHomologyFunctor _ G n).map _ = (relativeSingularHomologyFunctor _ G n).map _
  rw [← Functor.map_comp]; congr 1

private abbrev restricted (f : X → Y) (U : Set X) (he : IsOpenEmbedding (U.domRestrict f)) :
    TopCat.of U ⟶ Y := TopCat.ofHom ⟨U.domRestrict f, he.continuous⟩

-- The map given by the span X ← U → Y. Only the singleton hypotheses at the two ends matter.
private def onPatch (f : X → Y) (U : Set X) (ho : IsOpen U) (he : IsOpenEmbedding (U.domRestrict f))
    (x : X) (y : Y) (hx : x ∈ U) (eq : f x = y) (cx : IsClosed ({x} : Set X))
    (cy : IsClosed ({y} : Set Y)) : H G n X x ≅ H G n Y y :=
  (leg G n (TopCat.subspaceIncl U) ho.isOpenEmbedding_subtypeVal ⟨x, hx⟩ x rfl cx).symm ≪≫
    leg G n (restricted f U he) he ⟨x, hx⟩ y eq cy

private lemma restrEmb {f : X → Y} {U V : Set X} (h : V ⊆ U) (hv : IsOpen V)
    (he : IsOpenEmbedding (U.domRestrict f)) : IsOpenEmbedding (V.domRestrict f) :=
  he.comp (IsOpenEmbedding.inclusion h (hv.preimage continuous_subtype_val))

private lemma shrink (f : X → Y) {U V : Set X} (hu : IsOpen U) (hv : IsOpen V) (h : V ⊆ U)
    (he : IsOpenEmbedding (U.domRestrict f)) (x : X) (y : Y) (hx : x ∈ V) (eq : f x = y)
    (cx : IsClosed ({x} : Set X)) (cy : IsClosed ({y} : Set Y)) :
    onPatch G n f V hv (restrEmb h hv he) x y hx eq cx cy =
      onPatch G n f U hu he x y (h hx) eq cx cy := by
  let a : TopCat.of V ⟶ TopCat.of U := TopCat.ofHom (ContinuousMap.inclusion h)
  have ha : IsOpenEmbedding a := IsOpenEmbedding.inclusion h (hv.preimage continuous_subtype_val)
  let v : V := ⟨x, hx⟩
  let u : U := ⟨x, h hx⟩
  have cu : IsClosed ({u} : Set U) := by
    convert cx.preimage (continuous_subtype_val : Continuous ((↑) : U → X)) using 1
    ext z; exact Subtype.ext_iff
  let A := leg G n a ha v u rfl cu
  let B := leg G n (TopCat.subspaceIncl U) hu.isOpenEmbedding_subtypeVal u x rfl cx
  let C := leg G n (restricted f U he) he u y eq cy
  have ab := leg_comp G n a (TopCat.subspaceIncl U) ha hu.isOpenEmbedding_subtypeVal
    (x := v) (y := u) (z := x) rfl rfl cu cx
  have ac := leg_comp G n a (restricted f U he) ha he (x := v) (y := u) (z := y) rfl eq cu cy
  change (leg G n (a ≫ TopCat.subspaceIncl U) _ v x _ _).symm ≪≫
    leg G n (a ≫ restricted f U he) _ v y _ _ = B.symm ≪≫ C
  rw [← ab, ← ac]; apply Iso.ext; simp [B, C]

private lemma patch_exists (f : X → Y) (x : X) (hf : IsLocalHomeomorphOn f {x}) :
    ∃ U : Set X, x ∈ U ∧ IsOpen U ∧ IsOpenEmbedding (U.domRestrict f) := by
  obtain ⟨e, hx, rfl⟩ := hf x rfl
  exact ⟨e.source, hx, e.open_source, e.isOpenEmbedding_restrict⟩

/-- **Local homology transport by a homeomorphism germ.**
Suppose a function from $X$ to $Y$ is a homeomorphism between open neighborhoods of $x$ and
$f(x)$ when restricted there, and both marked points are closed. For any abelian group $G$
and $k\ge0$, it transports $H_k(X,X\setminus\{x\};G)$ isomorphically to
$H_k(Y,Y\setminus\{f(x)\};G)$ by restricting to a sheet, then including its image.
No global injectivity or continuity away from $x$ is required.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, for restriction of integral local homology to open neighborhoods
in spaces with closed points; §3.3, p. 234, for transport through a sheet of the orientation
cover. The germ isomorphism for abelian coefficients with only the marked points closed is
derived here. -/
def transport (f : X → Y) (x : X) (hf : IsLocalHomeomorphOn f {x})
    (cx : IsClosed ({x} : Set X)) (cy : IsClosed ({f x} : Set Y)) :
    localSingularHomology G n X x ≅ localSingularHomology G n Y (f x) :=
  let h := patch_exists f x hf
  onPatch G n f h.choose h.choose_spec.2.1 h.choose_spec.2.2 x (f x) h.choose_spec.1 rfl cx cy

private lemma transport_patch (f : X → Y) (x : X) (hf : IsLocalHomeomorphOn f {x})
    (cx : IsClosed ({x} : Set X)) (cy : IsClosed ({f x} : Set Y))
    {U : Set X} (hu : IsOpen U) (hx : x ∈ U) (he : IsOpenEmbedding (U.domRestrict f)) :
    transport G n f x hf cx cy = onPatch G n f U hu he x (f x) hx rfl cx cy := by
  let h := patch_exists f x hf
  let V := h.choose ∩ U
  have hv : IsOpen V := h.choose_spec.2.1.inter hu
  have hV : x ∈ V := ⟨h.choose_spec.1, hx⟩
  have left := shrink G n f h.choose_spec.2.1 hv inter_subset_left h.choose_spec.2.2 x _
    hV rfl cx cy
  exact left.symm.trans (shrink G n f hu hv inter_subset_right he x _ hV rfl cx cy)

/-- **Computing germ transport on an open sheet.**
Let $U$ be an open neighborhood of a closed point $x$ on which $f$ restricts to an open
embedding into $Y$, with $f(x)$ closed. The inclusion of $U$ into $X$ followed on local
homology by germ transport equals the map of punctured pairs induced by the restriction
of $f$ to $U$. This holds in any degree with abelian coefficients.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §3.3, p. 234, for the comparison of local orientations through an open sheet.
The identity for every such neighborhood and abelian coefficients is derived here. -/
theorem inclusion_transport (f : X → Y) (x : X) (hf : IsLocalHomeomorphOn f {x})
    (cx : IsClosed ({x} : Set X)) (cy : IsClosed ({f x} : Set Y)) {U : Set X}
    (hu : IsOpen U) (hx : x ∈ U) (he : IsOpenEmbedding (U.domRestrict f)) :
    let F : TopPair.{u} ⥤ AddCommGrpCat.{u} := relativeSingularHomologyFunctor _ G n
    let u : U := ⟨x, hx⟩
    F.map (puncturedPairMap (TopCat.subspaceIncl U) u fun _ => Subtype.val_injective.ne) ≫
      (transport G n f x hf cx cy).hom = F.map (puncturedPairMap
        (TopCat.ofHom (X := TopCat.of U) (Y := Y) ⟨U.domRestrict f, he.continuous⟩) u
        fun _ => he.injective.ne) := by
  rw [transport_patch G n f x hf cx cy hu hx he]
  let u : U := ⟨x, hx⟩
  let A := leg G n (TopCat.subspaceIncl U) hu.isOpenEmbedding_subtypeVal u x rfl cx
  let B := leg G n (restricted f U he) he u (f x) rfl cy
  exact A.hom_inv_id_assoc B.hom

/-- **Comparison with transport between homeomorphic neighborhoods.**
For a homeomorphism between open subsets of $X$ and $Y$ taking a closed point $x$ to a closed
point $y$, germ transport in each degree and with any abelian coefficients is the usual local
homology comparison: restrict to the source neighborhood, transport to the target neighborhood,
and include it in $Y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, for restriction of integral local homology to open neighborhoods
in spaces with closed points. Compatibility for germs with arbitrary abelian coefficients and
only the marked points closed is derived here. -/
theorem transport_eq_neighborhoodIso (e : OpenPartialHomeomorph X Y) (x : X) (hx : x ∈ e.source)
    (cx : IsClosed ({x} : Set X)) (cy : IsClosed ({e x} : Set Y)) :
    transport G n e x (fun z (hz : z = x) => ⟨e, hz ▸ hx, rfl⟩) cx cy =
      localSingularHomologyNeighborhoodIso G n e.open_source e.open_target
        e.toHomeomorphSourceTarget ⟨x, hx⟩ cx cy := by
  refine (transport_patch G n e x _ cx cy e.open_source hx e.isOpenEmbedding_restrict).trans ?_
  rfl

private lemma leg_congr {f g : X ⟶ Y} (e : f = g) (hf : IsOpenEmbedding f)
    (hg : IsOpenEmbedding g) (x : X) (y : Y) (fx : f x = y) (gx : g x = y) (cy) :
    leg G n f hf x y fx cy = leg G n g hg x y gx cy := by subst g; rfl

/-- **Local homology transport only depends on the germ.**
Suppose two functions from $X$ to $Y$ agree on a neighborhood of $x$ and are local
homeomorphisms there. Their maps on local homology with any abelian coefficients agree,
after identifying the identical target point. The source and target points must be closed.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, for dependence on an open neighborhood in integral local
homology in spaces with closed points. Independence of the representing function for arbitrary
abelian coefficients and only the marked points closed is derived here. -/
theorem transport_congr {f g : X → Y} (x : X) (hf : IsLocalHomeomorphOn f {x})
    (hg : IsLocalHomeomorphOn g {x}) (h : f =ᶠ[𝓝 x] g) (cx : IsClosed ({x} : Set X))
    (cy : IsClosed ({g x} : Set Y)) :
    transport G n f x hf cx (h.self_of_nhds.symm ▸ cy) ≪≫
      eqToIso (congrArg (localSingularHomology G n Y) h.self_of_nhds) =
        transport G n g x hg cx cy := by
  obtain ⟨U, hxU, hu, hfu⟩ := patch_exists f x hf
  obtain ⟨V, hxV, hv, hgv⟩ := patch_exists g x hg
  obtain ⟨O, hO, ho, hxO⟩ := mem_nhds_iff.mp h
  let W := (U ∩ V) ∩ O
  have hw : IsOpen W := (hu.inter hv).inter ho
  have hxW : x ∈ W := ⟨⟨hxU, hxV⟩, hxO⟩
  have hfw := restrEmb (show W ⊆ U from fun _ hz => hz.1.1) hw hfu
  have hgw := restrEmb (show W ⊆ V from fun _ hz => hz.1.2) hw hgv
  rw [transport_patch G n f x hf _ _ hw hxW hfw, transport_patch G n g x hg _ _ hw hxW hgw]
  have eq : restricted f W hfw = restricted g W hgw := by ext w; exact hO w.property.2
  let u : W := ⟨x, hxW⟩
  have transEq {A B : TopCat.{u}} (v : A ⟶ B) (hv : IsOpenEmbedding v)
      (a : A) (b b' : B) (e : v a = b) (e' : b = b') (cl : IsClosed ({b'} : Set B)) :
      leg G n v hv a b e (e'.symm ▸ cl) ≪≫ eqToIso (congrArg (H G n B) e') =
        leg G n v hv a b' (e.trans e') cl := by subst b'; simp
  unfold onPatch
  rw [Iso.trans_assoc]
  exact congrArg (fun k => (leg G n (TopCat.subspaceIncl W) hw.isOpenEmbedding_subtypeVal
    u x rfl cx).symm ≪≫ k) ((transEq (restricted f W hfw) hfw u (f x) (g x) rfl
      h.self_of_nhds cy).trans (leg_congr G n eq hfw hgw u (g x) h.self_of_nhds rfl cy))

theorem transport_id (x : X) (cx : IsClosed ({x} : Set X)) :
    transport G n id x (Homeomorph.refl X).isLocalHomeomorph.isLocalHomeomorphOn cx cx =
      Iso.refl _ := by
  have hu : IsOpenEmbedding ((univ : Set X).domRestrict id) :=
    isOpen_univ.isOpenEmbedding_subtypeVal
  refine (transport_patch G n (Y := X) id x _ cx cx isOpen_univ (mem_univ x) hu).trans ?_
  unfold onPatch; apply Iso.ext; exact Iso.inv_hom_id _

/-- **Composition of local homology transports.**
For composable functions locally homeomorphic at successive closed marked points, transport
on local homology for their composite is the composite of their transports. The final image
point is also required to be closed. The coefficient group is any abelian group.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 126, for restriction of integral local homology to open neighborhoods
in spaces with closed points; §3.3, p. 234, for the orientation-cover sheet comparison.
The composition law for abelian coefficients and only the marked points closed is derived here. -/
theorem transport_comp (f : X → Y) (g : Y → Z) (x : X) (hf : IsLocalHomeomorphOn f {x})
    (hg : IsLocalHomeomorphOn g {f x}) (cx : IsClosed ({x} : Set X))
    (cy : IsClosed ({f x} : Set Y)) (cz : IsClosed ({g (f x)} : Set Z)) :
    transport G n f x hf cx cy ≪≫ transport G n g (f x) hg cy cz =
      transport G n (g ∘ f) x (hg.comp hf (by simp)) cx cz := by
  obtain ⟨e, hx, rfl⟩ := hf x rfl
  obtain ⟨d, hy, rfl⟩ := hg (e x) rfl
  let W := (e.trans d).source
  have hw := (e.trans d).open_source
  have hxW : x ∈ W := ⟨hx, hy⟩
  have ef := restrEmb (show W ⊆ e.source from fun _ h => h.1) hw e.isOpenEmbedding_restrict
  have ec : IsOpenEmbedding (W.domRestrict (d ∘ e)) := (e.trans d).isOpenEmbedding_restrict
  let i := TopCat.subspaceIncl d.source
  let v : TopCat.of W ⟶ TopCat.of d.source := TopCat.ofHom
    ⟨fun w => ⟨e w, w.property.2⟩, ef.continuous.subtype_mk _⟩
  have hv : IsOpenEmbedding v :=
    IsOpenEmbedding.of_comp _ d.open_source.isOpenEmbedding_subtypeVal ef
  let w : W := ⟨x, hxW⟩
  let u : d.source := ⟨e x, hy⟩
  have cu : IsClosed ({u} : Set d.source) := by
    convert cy.preimage (continuous_subtype_val : Continuous ((↑) : d.source → Y)) using 1
    ext z; exact Subtype.ext_iff
  let J := leg G n i d.open_source.isOpenEmbedding_subtypeVal u (e x) rfl cy
  let B := leg G n (restricted d d.source d.isOpenEmbedding_restrict) d.isOpenEmbedding_restrict
    u (d (e x)) rfl cz
  let A := leg G n (TopCat.subspaceIncl W) hw.isOpenEmbedding_subtypeVal w x rfl cx
  have lij := leg_comp G n v i hv d.open_source.isOpenEmbedding_subtypeVal
    (x := w) (y := u) (z := e x) rfl rfl cu cy
  have lib := leg_comp G n v (restricted d d.source d.isOpenEmbedding_restrict) hv
    d.isOpenEmbedding_restrict (x := w) (y := u) (z := d (e x)) rfl rfl cu cz
  rw [transport_patch G n e x _ cx cy hw hxW ef,
    transport_patch G n d (e x) _ cy cz d.open_source hy d.isOpenEmbedding_restrict,
    transport_patch G n (d ∘ e) x _ cx cz hw hxW ec]
  change (A.symm ≪≫ leg G n (v ≫ i) _ w _ _ _) ≪≫ (J.symm ≪≫ B) =
    A.symm ≪≫ leg G n (v ≫ restricted d d.source d.isOpenEmbedding_restrict) _ w _ _ _
  rw [← lij, ← lib]; apply Iso.ext; simp [J, B]

end AlgebraicTopology.LocalHomologyGerm
