/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Homotopy.HomotopyGroupTrivial
public import MathlibExt.Topology.Homotopy.RelativeHomotopyCompression

/-!
# Maps induced on relative homotopy by maps of pairs

Postcomposition acts on homotopies through maps of triples, not homotopies fixed on the whole
boundary. In the relative path model the free cube coordinates give the group law in degrees
at least two. The path coordinate runs from the subspace to the chosen basepoint.

## References

* A. Hatcher, *Algebraic Topology*, the author's online edition
  (https://pi.math.cornell.edu/~hatcher/AT/AT.pdf, PDF dated 26 October 2022), §4.1, pp. 343–344.
  Page numbers here are those of that edition.
* J. P. May, *A Concise Course in Algebraic Topology*, University of Chicago Press, 1999,
  author's revised online edition, Chapter 9, §1, p. 65, and Chapter 5, §2, p. 41. May uses
  compactly generated mapping spaces and the reverse path orientation.
-/

@[expose] public section

open Set ContinuousMap Topology
open scoped unitInterval Topology.Homotopy

namespace ContinuousMap.HomotopicWith

variable {D X : Type*} [TopologicalSpace D] [TopologicalSpace X]

-- The stock constrained homotopy relation restricted to maps satisfying the predicate.
def setoid (P : C(D, X) → Prop) : Setoid {g : C(D, X) // P g} where
  r g h := g.val.HomotopicWith h.val P
  iseqv := ⟨fun g ↦ HomotopicWith.refl _ g.2, fun h ↦ h.symm, fun h k ↦ h.trans k⟩

end ContinuousMap.HomotopicWith

namespace RelativeHomotopy

variable {D X Y Z : Type*} [TopologicalSpace D] [TopologicalSpace X] [TopologicalSpace Y]
  [TopologicalSpace Z] {A : Set X} {B : Set Y} {C : Set Z} {x : A} {y : B} {z : C}

local notation "TR(" D ", " T ", " s ", " X ", " A ", " x ")" => HomotopicWith.setoid
  (fun g : C(D, X) ↦ MapsTo g T A ∧ g s = Subtype.val x)

/-- **Induced map on relative homotopy classes.** A continuous map $f:(X,A,x)\to(Y,B,y)$
sends the class of a continuous map $g:(D,T,s)\to(X,A,x)$ to the class of $f\circ g$. Here
$s\in T\subseteq D$, $g(T)\subseteq A$, and $g(s)=x$. Equivalence is
homotopy through maps that carry $T$ into the subspace and keep the marked point fixed.
For a positive-dimensional closed disk $D$, its boundary sphere $T$, and a boundary point $s$,
this is the induced map on relative homotopy classes in the disk model.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 343–344, for relative disk classes and the map of a pair. -/
def inducedMap (T : Set D) (s : T) (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    Quotient (TR(D, T, s, X, A, x)) → Quotient (TR(D, T, s, Y, B, y)) :=
  Quotient.map (fun g ↦ ⟨f.comp g.val, h.comp g.2.1, (congrArg f g.2.2).trans e⟩) (by
    rintro g k ⟨H⟩
    exact ⟨⟨(Homotopy.refl f).comp H.toHomotopy, fun t ↦
      ⟨h.comp (H.prop t).1, (congrArg f (H.prop t).2).trans e⟩⟩⟩)

@[simp] theorem inducedMap_mk (T : Set D) (s : T) (f : C(X, Y)) (h : MapsTo f A B)
    (e : f x = y) (g : C(D, X)) (hg : MapsTo g T A) (eg : g s = x) :
    inducedMap T s f h e (Quotient.mk _ ⟨g, hg, eg⟩) =
      Quotient.mk _ ⟨f.comp g, h.comp hg, (congrArg f eg).trans e⟩ := rfl

@[simp] theorem inducedMap_const (T : Set D) (s : T) (f : C(X, Y)) (h : MapsTo f A B)
    (e : f x = y) : inducedMap T s f h e (Quotient.mk _ ⟨const D x.val, fun _ _ ↦ x.2, rfl⟩) =
      Quotient.mk _ ⟨const D y.val, fun _ _ ↦ y.2, rfl⟩ := by
  apply congrArg (Quotient.mk _); apply Subtype.ext; ext; exact e

@[simp] theorem inducedMap_id (T : Set D) (s : T) (x : A) :
    inducedMap T s (ContinuousMap.id X) (mapsTo_id A) (x := x) (y := x) rfl = id := by
  funext a; induction a using Quotient.inductionOn with | _ g => rfl

theorem inducedMap_comp (T : Set D) (s : T) (f : C(X, Y)) (g : C(Y, Z))
    (hf : MapsTo f A B) (hg : MapsTo g B C) (ef : f x = y) (eg : g y = z) :
    inducedMap T s (g.comp f) (hg.comp hf) ((congrArg g ef).trans eg) =
      inducedMap T s g hg eg ∘ inducedMap T s f hf ef := by
  funext a; induction a using Quotient.inductionOn with | _ p => rfl

/-- **Based homotopies of pair maps induce equal maps.** If $f_0,f_1:(X,A,x)\to(Y,B,y)$
are homotopic through maps of triples, their induced maps on classes of maps
$(D,T,s)\to(X,A,x)$ agree.
The homotopy keeps $x$ at $y$ and sends $A$ into $B$ at every time; it need not fix $A$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, p. 344, for relative disk classes. -/
theorem inducedMap_congr (T : Set D) (s : T) {f g : C(X, Y)} (hf : MapsTo f A B)
    (hg : MapsTo g A B) (ef : f x = y) (eg : g x = y)
    (H : f.HomotopicWith g (fun F ↦ MapsTo F A B ∧ F x = y)) :
    inducedMap T s f hf ef = inducedMap T s g hg eg := by
  obtain ⟨H⟩ := H; funext a
  induction a using Quotient.inductionOn with | _ p =>
    apply Quotient.sound
    refine ⟨⟨H.toHomotopy.compContinuousMap p.val, fun t ↦ ⟨(H.prop t).1.comp p.2.1, ?_⟩⟩⟩
    change H (t, p.val s) = y; rw [p.2.2]; exact (H.prop t).2

section Disk

variable {n : ℕ}

local notation "𝔻" =>
  Subtype (Membership.mem (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1))
local notation "∂𝔻" => (Set.ofPred fun z : 𝔻 ↦ ‖Subtype.val z‖ = 1)

/-- **Induced map on disk-model relative homotopy classes.** Fix a boundary point $s$ of the
Euclidean unit disk $D^n$. A continuous map $f:(X,A,x)\to(Y,B,y)$, with $f(A)\subseteq B$ and
$f(x)=y$, sends the class in `DiskClass s x` of a map $g:(D^n,S^{n-1},s)\to(X,A,x)$ to the
class in `DiskClass s y` of $f\circ g$. It is `inducedMap` for the disk, its boundary sphere
and $s$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 343–344, for relative disk classes and the map of a pair. -/
def diskInducedMap (s : ∂𝔻) (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    DiskClass s x → DiskClass s y :=
  inducedMap ∂𝔻 s f h e

/-- **The disk-model induced map preserves the distinguished class.** For a boundary point $s$
of $D^n$ and a continuous map $f:(X,A,x)\to(Y,B,y)$, the induced map `DiskClass s x →
DiskClass s y` sends the class $0$ of the constant map at $x$ to the class $0$ of the constant
map at $y$.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 343–344, for relative disk classes and the map of a pair. -/
@[simp] theorem diskInducedMap_zero (s : ∂𝔻) (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    diskInducedMap s f h e 0 = 0 :=
  inducedMap_const ∂𝔻 s f h e

end Disk

local notation "RP(" X ", " A ", " x ")" =>
  Subtype (fun p : C(I, X) ↦ p 0 ∈ A ∧ p 1 = Subtype.val x)
local notation "CP(" X ", " A ", " x ")" =>
  (Subtype.mk (const I (Subtype.val x)) (And.intro (Subtype.property x) rfl) : RP(X, A, x))

-- Postcompose paths with their free endpoint in A and fixed endpoint x. The topology is the
-- ordinary compact-open subspace topology, not a separately chosen replacement topology.
def relativePathMap (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) : C(RP(X, A, x), RP(Y, B, y)) :=
  ⟨fun p ↦ ⟨f.comp p.val, h p.2.1, (congrArg f p.2.2).trans e⟩,
    ((ContinuousMap.continuous_postcomp f).comp continuous_subtype_val).subtype_mk _⟩

theorem relativePathMap_base (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    relativePathMap f h e (CP(X, A, x)) = CP(Y, B, y) := by apply Subtype.ext; ext; exact e

/-- **Homomorphism induced on relative homotopy groups.** In degree $k\ge2$, a based map of
pairs $(X,A,x)\to(Y,B,y)$ induces a group homomorphism. In the path model a representative
is a $(k-1)$-cube of paths starting in $A$ and ending at $x$, equal on the cube boundary to
the constant path at $x$. The induced homomorphism postcomposes each path by the given map.

Source: A. Hatcher, [*Algebraic Topology*](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf),
online edition, §4.1, pp. 343–344, for the relative cube model and induced homomorphism.

Source: J. P. May, [*A Concise Course in Algebraic
Topology*](https://www.math.uchicago.edu/~may/CONCISE/ConciseRevised.pdf), author's revised
online edition, Chapter 9, §1, p. 65, for the relative path-space model; Chapter 5, §2, p. 41,
for the compactly generated convention. Here the path direction is reversed and the ordinary
compact-open topology is used. -/
noncomputable def inducedHom (n : ℕ) (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y) :
    π_ (n + 1) (RP(X, A, x)) (CP(X, A, x)) →* π_ (n + 1) (RP(Y, B, y)) (CP(Y, B, y)) :=
  HomotopyGroup.mapOfEqMonoidHom (relativePathMap f h e) (relativePathMap_base f h e)

@[simp] theorem inducedHom_mk (n : ℕ) (f : C(X, Y)) (h : MapsTo f A B) (e : f x = y)
    (p : Ω^ (Fin (n + 1)) (RP(X, A, x)) (CP(X, A, x))) : inducedHom n f h e ⟦p⟧ =
      ⟦GenLoop.mapOfEq (relativePathMap f h e) (relativePathMap_base f h e) p⟧ := rfl

end RelativeHomotopy
