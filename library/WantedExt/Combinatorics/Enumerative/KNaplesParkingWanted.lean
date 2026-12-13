/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.Enumerative.NaplesRootedNoncrossingPartitions
public import Mathlib.Combinatorics.Enumerative.Catalan.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.RingTheory.PowerSeries.Basic
public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesOneFineNumber
public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPath
public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesPaddedPaths
public import MathlibExt.Combinatorics.Enumerative.AscendingNaplesRecurrence
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesBinaryTrees
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesDyckPath
public import MathlibExt.Combinatorics.Enumerative.DescendingNaplesPaddedDyckWord
public import MathlibExt.Combinatorics.Enumerative.KNaplesParking
public import MathlibExt.Combinatorics.Enumerative.KNaplesParkingInt
public import MathlibExt.Combinatorics.Enumerative.NaplesMarkedPolygonDissections
public import MathlibExt.Combinatorics.FineNumber
public import MathlibExt.Combinatorics.NoncrossingPartition.Basic
public import Mathlib.Combinatorics.Enumerative.Catalan.Tree

/-!
# k-Naples parking functions (wanted)

The remaining statement concerns ascending parking counts.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **A $2$-Naples parking example.** Under the $2$-Naples rule on the spots $1, \dots, 7$, the
cars with preferences $(6, 6, 6, 5, 5, 2, 1)$, arriving in order into an empty lot, all park, in
the spots $6, 5, 4, 3, 7, 2, 1$ respectively.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 1. -/
public theorem naplesPark_example :
    naplesPark 7 2 [] [6, 6, 6, 5, 5, 2, 1] = some [1, 2, 7, 3, 4, 5, 6] := by
  decide

/-- **A $2$-Naples parking function that is not $1$-Naples.** The preference
$(6, 6, 6, 5, 5, 2, 1)$ of length $7$ is a $2$-Naples parking function but not a $1$-Naples
parking function.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 1. -/
public theorem isNaplesParkingFunction_example :
    IsNaplesParkingFunction 2 ![6, 6, 6, 5, 5, 2, 1] ∧
      ¬ IsNaplesParkingFunction 1 ![6, 6, 6, 5, 5, 2, 1] := by
  decide

/-- **Naples counts for $n = 2$ and $k = 1$.** Among the preferences of length $2$ with entries
in $\{1, 2\}$, exactly $3$ are weakly increasing $1$-Naples parking functions ($I_{2,1} = 3$),
and exactly $2$ of these start with $1$ ($U_{2,1} = 2$); exactly $3$ are weakly decreasing
$1$-Naples parking functions, and exactly $1$ is weakly decreasing, $1$-Naples and not
$0$-Naples.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 4. -/
public theorem naplesCount_two_one :
    ascendingNaplesCount 2 1 = 3 ∧ ascendingNaplesOneCount 2 1 = 2 ∧
      descendingNaplesCount 2 1 = 3 ∧ descendingStrictNaplesCount 2 1 = 1 := by
  decide

/-- **A $1$-Dyck path that is not a $0$-Dyck path.** Write $U$ for an Up step $(1, 1)$ and $D$
for a Down step $(1, -1)$. The path $DUUD$ is a $1$-Dyck path of semilength $2$ but not a
$0$-Dyck path, and the path $UUD$ has height $1$ after its three steps.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 3. -/
public theorem isKDyckPath_example :
    IsKDyckPath 2 1 ![false, true, true, false] ∧ ¬ IsKDyckPath 2 0 ![false, true, true, false] ∧
      dyckStepHeight [DyckStep.U, DyckStep.U, DyckStep.D] 3 = 1 := by
  unfold IsKDyckPath latticeHeight dyckStepHeight
  decide

/-- **A $2$-Naples parking example on $\mathbb{Z}$.** Under the $2$-Naples rule on $\mathbb{Z}$,
the cars with preferences $(4, 2, 2, 2)$, arriving in order with no spot occupied, park in the
spots $4, 2, 1, 0$ respectively.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 2, Figure 1. -/
public theorem naplesParkInt_example :
    naplesParkInt 2 [] [4, 2, 2, 2] = [0, 1, 2, 4] := by
  decide

/-- **A $3$-Naples parking example on $\mathbb{Z}$.** Under the $3$-Naples rule on $\mathbb{Z}$,
the cars with preferences $(1, 2, 2, 5, 7, 7, 7, 3)$, arriving in order with no spot occupied,
park in the spots $1, 2, 0, 5, 7, 6, 4, 3$ respectively.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 2, Remark 2. -/
public theorem naplesParkInt_example_three :
    naplesParkInt 3 [] [1, 2, 2, 5, 7, 7, 7, 3] = [3, 4, 6, 7, 5, 0, 2, 1] := by
  decide

/-- **Left spine lengths of small binary trees.** The empty binary tree has left spine length
$0$, and the binary tree with three nodes, a root whose left child and right child have no
children, has left spine length $2$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 4 (Proposition 4.12). -/
public theorem leftSpineLength_examples :
    leftSpineLength (BinaryTree.nil : BinaryTree Unit) = 0 ∧
      leftSpineLength (BinaryTree.node () (BinaryTree.node () .nil .nil)
        (BinaryTree.node () .nil .nil)) = 2 := by
  decide

/-- **Examples of $r$-in-$s$ dissections.** For the convex polygons with vertices
$0, 1, \dots, s - 1$: the square ($s = 4$) with no diagonals is a $4$-in-$4$ dissection whose
quadrilateral has all four vertices; the pentagon ($s = 5$) with the single diagonal $(0, 2)$
is a $4$-in-$5$ dissection with quadrilateral on the vertices $0, 2, 3, 4$, but not with
quadrilateral on the vertices $0, 1, 2, 3$.

Source: J. P. Carvalho, P. E. Harris, G. Rojas Kirby, N. Tripeny and A. R. Vindas Meléndez,
*Enumerating k-Naples Parking Functions through Catalan Objects*, INTEGERS 24 (2024),
Article A44, Section 6 (Definition 6.1). -/
public theorem isInnerPolygonDissection_examples :
    IsInnerPolygonDissection 4 4 ∅ Finset.univ ∧
      IsInnerPolygonDissection 5 4 {(0, 2)} {0, 2, 3, 4} ∧
      ¬ IsInnerPolygonDissection 5 4 {(0, 2)} {0, 1, 2, 3} := by
  decide

end

end MetaMathlibExt
