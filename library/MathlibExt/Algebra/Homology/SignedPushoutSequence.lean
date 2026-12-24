/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.CategoryTheory.Abelian.CommSq
public import Mathlib.Algebra.Homology.HomologySequenceLemmas
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor

/-!
# The signed homology sequence for a pushout of chain complexes

The homology of the pushout may be identified with a chosen family of target objects. The
signed sequence and the lift formula use the ordinary connecting map for a short exact sequence.

## References

* Allen Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §2.1,
  pp. 116–117, Theorem 2.16; §2.2, pp. 149–150. Page numbers refer to that edition.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits HomologicalComplex
universe v u

namespace CategoryTheory.IsPushout
variable {C : Type u} [Category.{v} C] [Abelian C]
variable {I A B W : ChainComplex C ℕ} {i : I ⟶ A} {j : I ⟶ B} {l : A ⟶ W} {r : B ⟶ W}
variable (sq : IsPushout i j l r)

/-- **The signed short exact sequence of a chain pushout with a monic leg.** Let $W$ be the
pushout of $A \leftarrow I \to B$ in nonnegative chain complexes of an abelian category.
If $I\to A$ is monic, the sequence from $I$ to $A\oplus B$ to $W$ is short exact, with the
negative sign on the component to $B$ and positive signs on both maps into $W$.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.2, pp. 149–150, for the signed short exact sequence of integral small chains.
The statement for chain pushouts in an abelian category is derived here. -/
theorem signedSequence_shortExact (hi : Mono i) : sq.shortComplex.ShortExact where
  exact := sq.exact_shortComplex
  epi_g := sq.epi_shortComplex_g
  mono_f := @biprod.mono_lift_of_mono_left _ _ _ _ _ _ _ i (-j) hi

attribute [local instance] preservesBinaryBiproducts_of_preservesBiproducts
private abbrev H (n : ℕ) := homologyFunctor C (ComplexShape.down ℕ) n

/-- **Transport of the signed homology sequence of a chain pushout.** Let $W$ be the pushout
of $A\leftarrow I\to B$ in nonnegative chain complexes of an abelian category, with the
signed sequence $I\to A\oplus B\to W$ short exact. Choose isomorphisms $H_k(W)\cong V_k$.
For every $n\ge0$, the resulting six terms from $H_{n+1}(I)$ to $V_n$ are exact at the
four interior terms. The maps out of intersection homology have signs $(+,-)$, and the map
from $H_0(A)\oplus H_0(B)$ to $V_0$ is an epimorphism.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, Theorem 2.16, p. 117, for the long exact sequence of homology groups;
§2.2, pp. 149–150, for its signed small-chain application. Transport to specified target
objects for chain pushouts in an abelian category is derived here. -/
theorem signedSequence_exact (hs : sq.shortComplex.ShortExact)
    {V : ℕ → C} (e : ∀ k, W.homology k ≅ V k) (n : ℕ) :
    let a := fun k => biprod.lift (homologyMap i k) (-(homologyMap j k))
    let b := fun k => biprod.desc (homologyMap l k) (homologyMap r k) ≫ (e k).hom
    (ComposableArrows.mk₅ (a (n + 1)) (b (n + 1)) ((e (n + 1)).inv ≫ hs.δ (n + 1) n rfl)
      (a n) (b n)).Exact ∧ Epi (b 0) := by
  intro a b
  let m := fun k => (H (C := C) k).mapBiprod A B
  have hf (k : ℕ) : homologyMap sq.shortComplex.f k ≫ (m k).hom = a k :=
    (biprod.map_lift_mapBiprod (H k) _ _ i (-j)).trans
      (congrArg (biprod.lift (homologyMap i k)) ((H k).map_neg (f := j)))
  have hg (k : ℕ) : homologyMap sq.shortComplex.g k ≫ (e k).hom = (m k).hom ≫ b k := by
    have h := (biprod.mapBiprod_hom_desc (H k) _ _ l r).symm
    exact (congrArg (· ≫ (e k).hom) h).trans (Category.assoc ..)
  let iso : HomologySequence.composableArrows₅ hs (n + 1) n rfl ≅
      ComposableArrows.mk₅ (a (n + 1)) (b (n + 1)) ((e (n + 1)).inv ≫ hs.δ (n + 1) n rfl)
        (a n) (b n) :=
    ComposableArrows.isoMk₅ (Iso.refl _) (m (n + 1)) (e (n + 1)) (Iso.refl _) (m n) (e n)
      ((hf _).trans (Category.id_comp _).symm) (hg _) (by
        exact (Category.comp_id _).trans ((e (n + 1)).hom_inv_id_assoc _).symm)
      ((hf _).trans (Category.id_comp _).symm) (hg _)
  refine ⟨ComposableArrows.exact_of_iso iso
    (HomologySequence.composableArrows₅_exact hs _ _ rfl), ?_⟩
  have : Epi sq.shortComplex.g := hs.epi_g
  have hm := epi_homologyMap_of_epi_of_not_rel sq.shortComplex.g 0 (by simp)
  have ht : Epi ((m 0).hom ≫ b 0) := hg 0 ▸ epi_comp' hm (inferInstance : Epi (e 0).hom)
  exact @epi_of_epi _ _ _ _ _ (m 0).hom (b 0) ht

end CategoryTheory.IsPushout

namespace CategoryTheory.ShortComplex.ShortExact
variable {C : Type u} [Category.{v} C] [Abelian C]

/-- **A fixed lift of a cycle determines a unique boundary cycle.** In a short exact sequence
$0\to I\to B\to W\to0$ of nonnegative chain complexes of an abelian category, let $b$ lift a
cycle $z$ in degree $n+1$ of $W$. There is a unique degree-$n$ chain $w$ of $I$ that is a
cycle, maps to $db$, and whose class is the connecting image of $[z]$. The chains may be families
parametrized by any object, provided the lift $b$ is given.

Source: Allen Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §2.1, p. 116, for the unique cycle obtained from a fixed lift in a short exact
sequence of abelian-group complexes. The arbitrary parameter-object version is derived here. -/
theorem existsUnique_boundary_of_lift {S : ShortComplex (ChainComplex C ℕ)} (h : S.ShortExact)
    (n : ℕ) {T : C} (z : T ⟶ S.X₃.X (n + 1)) (hz : z ≫ S.X₃.d (n + 1) n = 0)
    (b : T ⟶ S.X₂.X (n + 1)) (hb : b ≫ S.g.f (n + 1) = z) :
    ∃! w : T ⟶ S.X₁.X n, ∃ hw : w ≫ S.X₁.d n ((ComplexShape.down ℕ).next n) = 0,
      w ≫ S.f.f n = b ≫ S.X₂.d (n + 1) n ∧
      S.X₃.liftCycles z n (by simp) hz ≫ S.X₃.homologyπ (n + 1) ≫ h.δ (n + 1) n rfl =
        S.X₁.liftCycles w _ rfl hw ≫ S.X₁.homologyπ n := by
  have hd := (shortExact_iff_degreewise_shortExact S).mp h n
  have : Mono (S.map (eval _ _ n)).f := hd.mono_f
  have hk : (b ≫ S.X₂.d (n + 1) n) ≫ S.g.f n = 0 := by
    rw [Category.assoc, ← S.g.comm, ← Category.assoc, hb, hz]
  let w := hd.exact.lift _ hk
  have hf : w ≫ S.f.f n = b ≫ S.X₂.d (n + 1) n := hd.exact.lift_f _ _
  have : Mono S.f := h.mono_f
  have hw : w ≫ S.X₁.d n ((ComplexShape.down ℕ).next n) = 0 := by
    apply (cancel_mono (S.f.f _)).mp
    rw [Category.assoc, ← S.f.comm, ← Category.assoc, hf, Category.assoc, S.X₂.d_comp_d,
      comp_zero, zero_comp]
  exact ⟨w, ⟨hw, hf, h.δ_eq _ _ rfl z hz b hb w hf _ rfl⟩,
    fun _ ⟨_, h', _⟩ => (cancel_mono (S.f.f n)).mp (h'.trans hf.symm)⟩

end CategoryTheory.ShortComplex.ShortExact
