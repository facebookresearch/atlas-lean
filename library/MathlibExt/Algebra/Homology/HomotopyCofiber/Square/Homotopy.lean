/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.LocalImages
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.CoefficientFunctor
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Horizontal
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Kernels
public import MathlibExt.Algebra.Homology.HomotopyCofiber.Square.Homotopy.Triangles

/-!
# Original filled cofiber squares, coefficient cubes and native triangles

A square retains its two original chain maps and a chosen native homotopy.
Vertical pasting gives a category of filled arrows, and horizontal pasting
retains the original common middle map. The actual cofiber map uses the
positive correction in every complex shape, including missing neighbors.

Additive coefficients retain the original corrections and give coefficient-
natural cubes and comparisons of specified cofiber diagrams. Exact component
criteria detect every correction and identify the source indices represented
by cofiber summands. The coefficient comparison is the native cofiber iso,
with only the image biproducts earned from each specified source cofiber.

On integer cochains the map agrees with the existing general-endpoint native
mapping-cone map. Its second and third native triangle squares, the original
negative-fst shift convention, and the three components of the native quotient
triangle map are retained under the chosen pasting.
-/

@[expose] public section
