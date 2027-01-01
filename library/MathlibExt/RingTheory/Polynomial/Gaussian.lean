/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.RingTheory.Polynomial.ContentIdeal

@[expose] public section

open Polynomial

/-- A polynomial `f` over a commutative ring is Gaussian if multiplying any polynomial `g`
by `f` multiplies the content ideal of `g` by that of `f`.

Source: [N. Epstein and J. Shapiro, *Gaussian elements of a semicontent algebra*
(arXiv:1708.02364v2, §1, p. 1, after (1))][epsteinShapiro2018gaussian]. -/
def Polynomial.IsGaussian {R : Type*} [CommRing R] (f : R[X]) : Prop :=
  ∀ g : R[X], (f * g).contentIdeal = f.contentIdeal * g.contentIdeal

/-- A commutative ring is Gaussian if every univariate polynomial over it is Gaussian.

Source: [N. Mahdou and M. A. S. Moutui, *Gaussian property in amalgamated algebras along an ideal*
(arXiv:1404.4045v1, Definition 1.1(2), p. 2)][mahdouMoutui2015gaussian]. -/
def IsGaussianRing (R : Type*) [CommRing R] : Prop :=
  ∀ f : R[X], f.IsGaussian
