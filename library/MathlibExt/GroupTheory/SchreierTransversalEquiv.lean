/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
-- Original implementation credit: Avocado.
module

public import MathlibExt.GroupTheory.SchreierTransversal

/-!
# Transport of Schreier decompositions by group equivalences

For a multiplicative equivalence e : G ≃* G′, restriction gives H ≃* e(H), and the image e(T)
of a right transversal T for H is a right transversal for e(H). The decomposition tg =
a(t,g)r(t,g) transports to e(t)e(g) = e(a(t,g))e(r(t,g)).

Representative scans and subgroup factor tuples commute with coordinatewise application of e.
These constructions allow independent source and target group universe levels.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open Subgroup.RightTransversal

namespace Subgroup.RightTransversal

universe u v

variable {G : Type u} {G' : Type v} [Group G] [Group G'] {H : Subgroup G}

/-- **Image of a transversal representative**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
t\longmapsto e(t).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
def mapMulEquivRep (e : G ≃* G') (T : H.RightTransversal)
    (t : (T : Set G)) : G' :=
  e (t : G)

/-- **Image set of a right transversal**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
e(T) = \{e(t):t\in T\}.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
def mapMulEquivSet (e : G ≃* G') (T : H.RightTransversal) : Set G' :=
  Set.range (mapMulEquivRep e T)

/-- **Equivalence onto the representative image set**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
T\overset{\sim}{\longrightarrow}e(T), \qquad t\longmapsto e(t).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def mapMulEquivRangeEquiv (e : G ≃* G')
    (T : H.RightTransversal) :
    (T : Set G) ≃ ↥(mapMulEquivSet e T : Set G') :=
  Equiv.ofInjective (mapMulEquivRep e T)
    (e.injective.comp Subtype.val_injective)

/-- **Values of the representative image-set equivalence**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
\iota_{e(T)}(e_T(t)) = e(t).
\]

Source: derived here.
-/
theorem mapMulEquivRangeEquiv_coe_apply (e : G ≃* G')
    (T : H.RightTransversal)
    (t : (T : Set G)) :
    ((mapMulEquivRangeEquiv e T t :
      ↥(mapMulEquivSet e T : Set G')) : G') = e (t : G) :=
  rfl

/-- **Right transversal transported by a group equivalence**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
e(T)\text{ is a right transversal for }e(H)\le G'.
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable abbrev mapMulEquiv (e : G ≃* G') (T : H.RightTransversal) :
    (H.map (e : G →* G')).RightTransversal := by
  refine ⟨mapMulEquivSet e T, ?_⟩
  change Function.Bijective
    (fun p : (H.map (e : G →* G')) × ↥(mapMulEquivSet e T : Set G') =>
      (p.1 : G') * (p.2 : G'))
  let d : (H.map (e : G →* G')) × ↥(mapMulEquivSet e T : Set G') ≃
      H × ↥(T : Set G) :=
    Equiv.prodCongr (e.subgroupMap H).symm.toEquiv
      (mapMulEquivRangeEquiv e T).symm
  have hb : Function.Bijective
      (e.toEquiv ∘ (fun p : H × ↥(T : Set G) =>
        (p.1 : G) * (p.2 : G)) ∘ d) :=
    e.bijective.comp (T.2.comp d.bijective)
  have hfun :
      (fun p : (H.map (e : G →* G')) × ↥(mapMulEquivSet e T : Set G') =>
        (p.1 : G') * (p.2 : G')) =
      (e.toEquiv ∘ (fun p : H × ↥(T : Set G) =>
        (p.1 : G) * (p.2 : G)) ∘ d) := by
    funext p
    change (p.1 : G') * (p.2 : G') =
      e (((d p).1 : G) * ((d p).2 : G))
    rw [map_mul]
    congr 1
    · change (p.1 : G') =
        e (((e.subgroupMap H).symm p.1 : H) : G)
      exact (congrArg Subtype.val
        ((e.subgroupMap H).apply_symm_apply p.1)).symm
    · change (p.2 : G') = e
        (((mapMulEquivRangeEquiv e T).symm p.2 : (T : Set G)) : G)
      exact (congrArg Subtype.val
        ((mapMulEquivRangeEquiv e T).apply_symm_apply p.2)).symm
  rw [hfun]
  exact hb

/-- **Equivalence between a transversal and its transport**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
e_T:T\overset{\sim}{\longrightarrow}e(T), \qquad e_T(t) = e(t).
\]

Source: J. Neukirch, A. Schmidt and K. Wingberg, *Cohomology of Number Fields*,
2nd ed., electronic edition 2.3, Chapter I, §5, subsection 4, "Corestriction",
p. 47 (not read; unverified).
-/
noncomputable def mapMulEquivRepEquiv (e : G ≃* G')
    (T : H.RightTransversal) :
    (T : Set G) ≃ ((mapMulEquiv e T : Set G')) :=
  mapMulEquivRangeEquiv e T

/-- **Values of the transported-transversal equivalence**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
\iota_{e(T)}(e_T(t)) = e(t).
\]

Source: derived here.
-/
theorem mapMulEquivRepEquiv_coe_apply (e : G ≃* G')
    (T : H.RightTransversal) (t : (T : Set G)) :
    ((mapMulEquivRepEquiv e T t : ((mapMulEquiv e T : Set G'))) : G') =
      e (t : G) :=
  rfl

/-- **Schreier decompositions commute with group equivalences**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
(a_{e(T)}(e_T(t), e(g)), r_{e(T)}(e_T(t), e(g))) = (\bar e(a_T(t, g)), e_T(r_T(t, g))).
\]

Source: derived here.
-/
theorem mapMulEquiv_schreierDecomposition (e : G ≃* G')
    (T : H.RightTransversal) (t : (T : Set G)) (g : G) :
    ((mapMulEquiv e T).schreierFactor (mapMulEquivRepEquiv e T t) (e g),
        (mapMulEquiv e T).schreierRep
          (mapMulEquivRepEquiv e T t) (e g)) =
      (e.subgroupMap H (T.schreierFactor t g),
        mapMulEquivRepEquiv e T (T.schreierRep t g)) := by
  apply (mapMulEquiv e T).2.1
  calc
    ((mapMulEquiv e T).schreierFactor
          (mapMulEquivRepEquiv e T t) (e g) : G') *
        ((mapMulEquiv e T).schreierRep
          (mapMulEquivRepEquiv e T t) (e g) : G') =
      (mapMulEquivRepEquiv e T t : G') * e g :=
        (mapMulEquiv e T).schreierFactor_mul_schreierRep
          (mapMulEquivRepEquiv e T t) (e g)
    _ = e ((t : G) * g) := by rw [mapMulEquivRepEquiv_coe_apply, map_mul]
    _ = e ((T.schreierFactor t g : G) *
        (T.schreierRep t g : G)) := by
      rw [T.schreierFactor_mul_schreierRep]
    _ = (e.subgroupMap H (T.schreierFactor t g) : G') *
        (mapMulEquivRepEquiv e T (T.schreierRep t g) : G') := by
      rw [map_mul, mapMulEquivRepEquiv_coe_apply]
      rfl

/-- **Transport of Schreier representatives**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
r_{e(T)}(e_T(t), e(g)) = e_T(r_T(t, g)).
\]

Source: derived here.
-/
theorem mapMulEquiv_schreierRep (e : G ≃* G')
    (T : H.RightTransversal) (t : (T : Set G)) (g : G) :
    (mapMulEquiv e T).schreierRep (mapMulEquivRepEquiv e T t) (e g) =
      mapMulEquivRepEquiv e T (T.schreierRep t g) :=
  congrArg Prod.snd (mapMulEquiv_schreierDecomposition e T t g)

/-- **Transport of Schreier subgroup factors**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
a_{e(T)}(e_T(t), e(g)) = \bar e(a_T(t, g)).
\]

Source: derived here.
-/
theorem mapMulEquiv_schreierFactor (e : G ≃* G')
    (T : H.RightTransversal) (t : (T : Set G)) (g : G) :
    (mapMulEquiv e T).schreierFactor (mapMulEquivRepEquiv e T t) (e g) =
      e.subgroupMap H (T.schreierFactor t g) :=
  congrArg Prod.fst (mapMulEquiv_schreierDecomposition e T t g)

end Subgroup.RightTransversal

namespace Subgroup.RightTransversal

universe u v

variable {G : Type u} {G' : Type v} [Group G] [Group G'] {H : Subgroup G}

/-- **Transport of finite representative scans**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
r^i_{e(T)}(e_T(t), e\mathbf g) = e_T(r^i_T(t, \mathbf g)), \qquad0\le i\le n.
\]

Source: derived here.
-/
theorem mapMulEquiv_schreierRepScan {n : ℕ}
    (e : G ≃* G') (T : H.RightTransversal)
    (t : (T : Set G)) (g : Fin n → G) (i : Fin (n + 1)) :
    (Subgroup.RightTransversal.mapMulEquiv e T).schreierRepScan
        (Subgroup.RightTransversal.mapMulEquivRepEquiv e T t) (fun j ↦ e (g j)) i =
      Subgroup.RightTransversal.mapMulEquivRepEquiv e T (T.schreierRepScan t g i)
        := by
  induction i using Fin.induction with
  | zero =>
      simp only [schreierRepScan_get_zero]
  | succ i ih =>
      rw [schreierRepScan_get_succ, ih,
        Subgroup.RightTransversal.mapMulEquiv_schreierRep e T,
        schreierRepScan_get_succ]

/-- **Transport of finite subgroup factor tuples**

Let \(e:G\cong G\prime\) be a group isomorphism, with independent group universes, and let
\(T\) be a right transversal for \(H\le G\). Write \(tg=a_T(t,g)r_T(t,g)\), \(e_T(t)=e(t)\),
and \(\bar e:H\cong e(H)\) for the restricted isomorphism. For a tuple \(\mathbf g\) of length
\(n\), the superscript \(i\) denotes the representative scan and \(\mathbf a\) the factor
tuple.

\[
\mathbf a_{e(T)}(e_T(t), e\mathbf g) = \bar e\mathbf a_T(t, \mathbf g).
\]

Source: derived here.
-/
theorem mapMulEquiv_schreierFactorTuple {n : ℕ}
    (e : G ≃* G') (T : H.RightTransversal)
    (t : (T : Set G)) (g : Fin n → G) :
    (Subgroup.RightTransversal.mapMulEquiv e T).schreierFactorTuple
        (Subgroup.RightTransversal.mapMulEquivRepEquiv e T t) (fun j ↦ e (g j)) =
      fun i ↦ e.subgroupMap H (T.schreierFactorTuple t g i) := by
  funext i
  unfold schreierFactorTuple
  rw [Subgroup.RightTransversal.mapMulEquiv_schreierRepScan e T]
  exact Subgroup.RightTransversal.mapMulEquiv_schreierFactor e T
    (T.schreierRepScan t g i.castSucc) (g i)

end Subgroup.RightTransversal
