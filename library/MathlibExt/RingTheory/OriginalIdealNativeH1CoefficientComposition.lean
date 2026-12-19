/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.RingTheory.OriginalIdealCoefficientNativeH1Functoriality

/-!
# Actual original coefficient laws are retained by the native H1 functor

Use one explicit height carrier for a chain of original coefficient rings.
Actual representation morphisms retain identity and ordered composition. The
existing native cohomology functor then retains those laws. Annihilation of the
actual original ideal earns a zero representation map and a zero native H1 map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uG uR uS uT uH

namespace MathlibExt.UnitGroupLiftReconstruction.NativeBridge

open CategoryTheory
open MathlibExt.SquareZeroBoundary MathlibExt.UnitExtensionCoefficients
open MathlibExt.UnitGroupLiftReconstruction

variable {G : Type uG} [Group G]
variable {R : Type uR} [Ring R] {S : Type uS} [Ring S] {T : Type uT} [Ring T]

/-- **Actual original coefficient morphisms retain ordered ring-map composition.**
Fix a group \(G\), rings \(R,S,T\), two-sided ideals \(I,J,K\), maps
\(f:R\to S\), \(g:S\to T\) with \(f(I)\subseteq J\), \(g(J)\subseteq K\),
and \(v:G\to R^\times\). Use the carrier \(R\times S\times T\) as common height.
Then
\[\Phi_f\,\Phi_g=\Phi_{gf}.\]
The common actual ideal value is \(b\mapsto g(f(b))\), with no commutation of ring maps.

Source: derived here.
-/
theorem idealCoefficientNativeRepHomAtHeight_comp
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (K : Ideal T) [K.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (g : S →+* T) (k : J ≤ K.comap g) (v : G →* Rˣ) :
    idealCoefficientNativeRepHomAtHeight (R × S × T) I J f h v ≫
        idealCoefficientNativeRepHomAtHeight (R × S × T) J K g k (mappedUnitGroupBase f v) =
      idealCoefficientNativeRepHomAtHeight (R × S × T) I K (g.comp f)
        (fun _ hb => k (h hb)) v := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  rfl

/-- **The native H1 coefficient maps retain actual ordered ring-map composition.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let \(T\) be an
arbitrary ring, \(K\subseteq T\) a two-sided ideal, and \(g:S\to T\) a ring map with \(J\subseteq
g^{-1}(K)\).
The existing cohomology maps satisfy
\[H^1(\Phi_f)\,H^1(\Phi_g)=H^1(\Phi_{gf}).\]
This follows from the actual coefficient-morphism equality and the native
cohomology composition theorem, not an assumed additive or exactness property.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_comp
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (K : Ideal T) [K.IsTwoSided] (f : R →+* S) (h : I ≤ J.comap f)
    (g : S →+* T) (k : J ≤ K.comap g) (v : G →* Rˣ) :
    idealCoefficientNativeH1MapAtHeight (R × S × T) I J f h v ≫
        idealCoefficientNativeH1MapAtHeight (R × S × T) J K g k (mappedUnitGroupBase f v) =
      idealCoefficientNativeH1MapAtHeight (R × S × T) I K (g.comp f)
        (fun _ hb => k (h hb)) v := by
  unfold idealCoefficientNativeH1MapAtHeight
  rw [← groupCohomology.map_id_comp, idealCoefficientNativeRepHomAtHeight_comp]

/-- **The original identity coefficient gives the native representation identity.**
Fix a height carrier \(H\), group \(G\), ring \(R\), two-sided ideal \(I\), and
\(v:G\to R^\times\). For the actual identity ring coefficient,
\[\Phi_{\mathrm{id}_R}=\mathrm{id}_{A_I}.\]
The representation carrier and all original ideal values are retained.

Source: derived here.
-/
theorem idealCoefficientNativeRepHomAtHeight_id (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    idealCoefficientNativeRepHomAtHeight H I I (RingHom.id R) (fun _ hb => hb) v =
      𝟙 (idealConjugationIntRepAtHeight (R × H) I v) := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  rfl

/-- **The native H1 coefficient map retains the original ring identity.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(H:\mathrm{Type}\,u_H\) specify an auxiliary lift
height; no inhabitant or smallness condition is required.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_id (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (v : G →* Rˣ) :
    idealCoefficientNativeH1MapAtHeight H I I (RingHom.id R) (fun _ hb => hb) v =
      𝟙 (groupCohomology.H1 (idealConjugationIntRepAtHeight (R × H) I v)) := by
  unfold idealCoefficientNativeH1MapAtHeight
  rw [idealCoefficientNativeRepHomAtHeight_id, groupCohomology.map_id]

/-- **Actual annihilation of the original ideal earns the zero native coefficient morphism.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
If \(f_I(b)=0\) for every original \(b\in I\), then
\[\Phi_f=0.\]
The conclusion follows from original pointwise ideal values and native lifted maps.

Source: derived here.
-/
theorem idealCoefficientNativeRepHomAtHeight_eq_zero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : ∀ b : I, idealCoefficientAddMap I J f h b = 0) :
    idealCoefficientNativeRepHomAtHeight H I J f h v = 0 := by
  apply Rep.Hom.ext
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro b
  apply ULift.ext
  exact hf b.down

/-- **Original ideal annihilation earns the zero actual native H1 coefficient map.**
Fix a group \(G\), an arbitrary ring \(R\), a two-sided ideal \(I\subseteq R\), and an original
unit representation \(v:G\to R^\times\). Let \(S\) be an arbitrary ring, \(J\subseteq S\) a
two-sided ideal, and \(f:R\to S\) a ring map with \(I\subseteq f^{-1}(J)\). Let
\(H:\mathrm{Type}\,u_H\) specify an auxiliary lift height; no inhabitant or smallness condition is
required.
The existing native functor preserves the earned zero representation morphism, so
\[H^1(\Phi_f)=0.\]
No vanishing or desired zero-map hypothesis is imposed on native H1.

Source: derived here.
-/
theorem idealCoefficientNativeH1MapAtHeight_eq_zero (H : Type uH)
    (I : Ideal R) [I.IsTwoSided] (J : Ideal S) [J.IsTwoSided]
    (f : R →+* S) (h : I ≤ J.comap f) (v : G →* Rˣ)
    (hf : ∀ b : I, idealCoefficientAddMap I J f h b = 0) :
    idealCoefficientNativeH1MapAtHeight H I J f h v = 0 := by
  rw [idealCoefficientNativeH1MapAtHeight_functor,
    idealCoefficientNativeRepHomAtHeight_eq_zero H I J f h v hf, Functor.map_zero]

end MathlibExt.UnitGroupLiftReconstruction.NativeBridge
