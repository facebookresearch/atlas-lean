/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert00
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert01
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert02
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert03
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert04
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert05
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert06
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert07
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert08
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert09
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Quaternary.Cert10

/-!
# Universality of the quaternary escalators with a single certificate

Each of the 199 four-dimensional escalators outside `hard4`, of 207 in all, represents every
positive integer, except the one integer that `exceptional4` records for six of them. The proof
follows Bhargava: each escalator contains a ternary form `T` of `TernaryFacts` together with a
vector of norm `d` orthogonal to it, and a finite computation (`Quaternary.certOK`) shows that the
sublattice `T ⊥ ⟨d⟩` represents what is needed. The finitely many small numbers that this does not
settle get explicit vectors of the escalator itself. An example is escalator 17, the form
`x² + y² + 2 z² - 2 z w + 9 w²`: it takes the value `14` at `(-2, -1, -1, -1)`, but its sublattice
`x² + y² + 2 z² + 34 w²` does not represent `14`.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem

open Quaternary

/-- The 199 quaternary escalators outside `hard4` represent every positive integer, except
the one integer `exceptional4` records for six of them. -/
theorem univ4_easy (T : TernaryFacts) : ∀ j < escalators4.length, j ∉ hard4 →
    ∀ m : ℕ, 0 < m → (∀ e ∈ exceptional4, e.1 = j → m ≠ e.2) →
      Represents (ofList 4 (escalators4.getD j [])) m := by
  intro j hj hh
  have h207 : escalators4.length = 207 := rfl
  rw [h207] at hj
  by_cases h0 : j < 20
  · exact classOK_of_lt_00 T (by omega) h0 hh
  by_cases h1 : j < 40
  · exact classOK_of_lt_01 T (by omega) h1 hh
  by_cases h2 : j < 60
  · exact classOK_of_lt_02 T (by omega) h2 hh
  by_cases h3 : j < 80
  · exact classOK_of_lt_03 T (by omega) h3 hh
  by_cases h4 : j < 100
  · exact classOK_of_lt_04 T (by omega) h4 hh
  by_cases h5 : j < 120
  · exact classOK_of_lt_05 T (by omega) h5 hh
  by_cases h6 : j < 140
  · exact classOK_of_lt_06 T (by omega) h6 hh
  by_cases h7 : j < 160
  · exact classOK_of_lt_07 T (by omega) h7 hh
  by_cases h8 : j < 180
  · exact classOK_of_lt_08 T (by omega) h8 hh
  by_cases h9 : j < 200
  · exact classOK_of_lt_09 T (by omega) h9 hh
  exact classOK_of_lt_10 T (by omega) hj hh

end MathlibExt.NumberTheory.FifteenTheorem
