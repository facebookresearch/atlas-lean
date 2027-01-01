/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Authors: @toskua
-/
module

public import MathlibExt.Algebra.Category.ModuleCat.TorBalancedNaturality
public import MathlibExt.CategoryTheory.Abelian.LeftDerived.ParameterMap
public import MathlibExt.CategoryTheory.Iso
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.TensorProduct.RightExactness
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.DegreeZero
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.SecondVariable
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.SecondVariableNaturality
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.FirstVariable
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.FirstVariableSequenceNaturality
public import MathlibExt.Algebra.Category.ModuleCat.NativeTorLongExactUniverse.FirstVariableCoefficientNaturality

/-!
# Tor connecting homomorphisms and exact windows in both variables

Let R be commutative in universe u and coefficient modules lie in W=max(u,v). Tensoring with any
fixed module is right exact, so Tor_0^R(M,N)≅M⊗_R N. For 0→A→B→C→0, the canonical connecting map
δ_q:Tor_{q+1}(M,C)→Tor_q(M,A) joins the five-arrow exact window
Tor_{q+1}(M,A)→Tor_{q+1}(M,B)→Tor_{q+1}(M,C)→Tor_q(M,A)→Tor_q(M,B)→Tor_q(M,C). Its degree-zero
final map is epic.

The connecting maps are natural both in maps of short exact sequences and in the fixed
coefficient M. If Tor_{q+1}(M,B)=0 and Tor_q(M,a)=0, then δ_q is an isomorphism. Canonical Tor
symmetry defines the corresponding first-variable connecting map and identifies its complete
window with the second-variable one, preserving all coefficient maps and the degree-zero
epimorphism. The lift height v is independent of u.
-/
