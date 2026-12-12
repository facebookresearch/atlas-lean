/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.LinearAlgebra.Charpoly.ToMatrix
public import Mathlib.LinearAlgebra.Semisimple
public import Mathlib.LinearAlgebra.Trace
public import MathlibExt.LinearAlgebra.FiniteTraceConjugacy
public import MathlibExt.LinearAlgebra.FiniteTraceDetermination

/-!
# Determining an invertible endomorphism from finitely many power traces

Over the same field of characteristic zero, two invertible endomorphisms of vector spaces of
dimensions at most `r` have the same characteristic polynomial if their traces agree on any `2 * r`
consecutive positive powers. The semisimple conjugacy criterion is proved in
`MathlibExt.LinearAlgebra.FiniteTraceConjugacy` and re-exported here. The vector spaces may
have different dimensions; no equality of dimensions is assumed.

Invertibility matters when the interval starts after the zeroth power: zero
eigenvalues do not contribute to any positive power trace. Characteristic zero
ensures that traces detect eigenvalue multiplicities. Semisimplicity is needed
for conjugacy, since traces do not detect the sizes of Jordan blocks.

## References

* P. Deligne, *Finitude de l'extension de Q engendrée par des traces de Frobenius,
  en caractéristique finie*, Moscow Mathematical Journal 12 (2012), 497–514,
  Lemma 2.9.
* A. Rojas León, *An effective criterion for finite monodromy of ℓ-adic sheaves*,
  https://arxiv.org/abs/2207.07155, proof of Theorem 4, which applies Deligne's
  lemma to the geometrically constant factors of semisimple sheaves.

These statements use Mathlib's actual trace, characteristic polynomial and
`Module.End.IsSemisimple`; they introduce no additional cohomology or sheaf
interface. No source code has been copied from the references.
-/
