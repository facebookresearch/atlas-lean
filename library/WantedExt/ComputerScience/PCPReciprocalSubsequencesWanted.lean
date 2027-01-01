/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Decidability.PCP
public import Mathlib.Order.Hom.Basic

@[expose] public section

set_option autoImplicit false

namespace WantedExt.ComputerScience.PCPReciprocalSubsequencesWanted

open Cslib.Decidability.Post (Domino NonemptyWords top bottom IsSolution PCP)

/-- **Reciprocal subsequences recover a PCP solution.** Let $P=((u_1,v_1),\ldots,(u_n,v_n))$
be a Post correspondence instance over a finite alphabet, with $n\ge 1$ and all words nonempty.
For index sequences $I=(i_1,\ldots,i_k)$ and $J=(j_1,\ldots,j_m)$ with $k\ge 1$, put
$V(I)=v_{i_1}\cdots v_{i_k}$ and $U(J)=u_{j_1}\cdots u_{j_m}$. Suppose there are strictly
increasing maps of positions preserving the entries in both directions between $I$ and $J$,
and likewise between $V(I)$ and $U(J)$. Then $I=J$ and $V(I)=U(J)$. The lengths satisfy
$k=m$ and $|V(I)|=|U(J)|$, and each of the four maps is onto its target. The dominoes
selected by $I$, in order, form a nonempty solution of $P$, so $P$ is solvable.
The finiteness of the alphabet restricts the input class.

Source: Parosh Aziz Abdulla, Mohamed Faouzi Atig, Adwait Godbole, Shankara Narayanan Krishna
and Viktor Vafeiadis, “The Decidability of Verification under PS 2.0”, ESOP (2021), §3,
proof of Theorem 3.1, doi:10.1007/978-3-030-72019-3_1. -/
theorem_wanted isSolution_of_reciprocal_subsequences
    {α : Type*} [_hα : Finite α] (P : List (Domino α))
    (hn : 1 ≤ P.length) (hwords : NonemptyWords P)
    (I J : List (Fin P.length)) (hI : I ≠ []) :
    let s := I.map P.get
    let v := bottom s
    let u := top (J.map P.get)
    ∀ (ij : Fin I.length ↪o Fin J.length) (ji : Fin J.length ↪o Fin I.length)
      (vu : Fin v.length ↪o Fin u.length) (uv : Fin u.length ↪o Fin v.length)
      (_hij : ∀ p, I.get p = J.get (ij p))
      (_hji : ∀ p, J.get p = I.get (ji p))
      (_hvu : ∀ p, v.get p = u.get (vu p))
      (_huv : ∀ p, u.get p = v.get (uv p)),
      I = J ∧ v = u ∧
        (I.length = J.length ∧ v.length = u.length) ∧
        (Function.Surjective ij ∧ Function.Surjective ji) ∧
        (Function.Surjective vu ∧ Function.Surjective uv) ∧
        IsSolution P s ∧ PCP P

end WantedExt.ComputerScience.PCPReciprocalSubsequencesWanted
