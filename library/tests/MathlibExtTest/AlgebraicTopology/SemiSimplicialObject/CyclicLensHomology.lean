/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.AlgebraicTopology.SemiSimplicialObject.CyclicLensHomology

/-! # Ordinary-import checks for marked cyclic tetrahedral homology -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicTopology CyclicTetrahedra
open scoped BigOperators

variable {n : ℕ} [NeZero n]

example (i : ZMod n) (e : Fin 2 ↪o Fin 3) :
    label i (e.trans (Fin.succAboveOrderEmb 2)) =
      label (i + 1) (e.trans (Fin.succAboveOrderEmb (3 : Fin 4))) := vertical i e

example (i : ZMod n) (e : Fin 2 ↪o Fin 3) :
    label i (e.trans (Fin.succAboveOrderEmb 1)) =
      label (i + 1) (e.trans (Fin.succAboveOrderEmb (0 : Fin 4))) := cap i e

example : Nat.card (Cell 1 1) = 3 := (counts 1).2.1
example : Nat.card (Cell 2 2) = 4 := (counts 2).2.2.1
example : Nat.card (Cell n 0) = 2 := (counts n).1
example : Nat.card (Cell n 3) = n := (counts n).2.2.2
example (k : ℕ) : IsEmpty (Cell n (k + 4)) := inferInstance
example : spoke (0 : ZMod 2) ≠ spoke 1 := spoke_inj.ne (by decide)

example (i : ZMod n) : restrict (Fin.succAboveOrderEmb (0 : Fin 4)) (sector i) =
    bottom (i - 1) := sector_faces i 0
example (i : ZMod n) : restrict (Fin.succAboveOrderEmb (2 : Fin 4)) (sector i) =
    wall (i + 1) := sector_faces i 2

example (s : ZMod n → ℤ) (h : ∑ i, s i = 0) :
    CyclicSum.diff (CyclicSum.partialSum s) = s := CyclicSum.diff_prefix _ h

example : chains n = SemiSimplicialAlternatingFaceMapComplex.obj
    (diagram n ⋙ ModuleCat.free ℤ) := chains_eq n

example (i : ZMod n) : ((chains n).d 1 0) (gen (spoke i)) =
    gen (rim n) - gen (pole n) := (edge_boundary i).2.2
example (i : ZMod n) : ((chains n).d 2 1) (gen (bottom i)) =
    gen (equator n) + gen (spoke i) - gen (spoke (i + 1)) := bottom_boundary i
example (i : ZMod n) : ((chains n).d 2 1) (gen (wall i)) =
    gen (axis n) + gen (spoke (i - 1)) - gen (spoke i) := wall_boundary i
example (i : ZMod n) : ((chains n).d 3 2) (gen (sector i)) =
    gen (bottom (i - 1)) - gen (bottom i) + gen (wall (i + 1)) - gen (wall i) :=
  sector_boundary i

example (x : Cell n 1 →₀ ℤ) : ((chains n).d 1 0) x = 0 ↔
    (∑ i : ZMod n, x (spoke i)) = 0 := edge_cycle x
example (x : Cell n 1 →₀ ℤ) (h : ((chains n).d 1 0) x = 0) :
    (∃ y : Cell n 2 →₀ ℤ, ((chains n).d 2 1) y = x) ↔ residue x = 0 := edge_boundary_iff x h
example (x : Cell n 1 →₀ ℤ) : residue x = ((x (axis n) + x (equator n) -
    ∑ i, CyclicSum.partialSum (fun j ↦ x (spoke j)) i : ℤ) : ZMod n) := residue_formula x

example : (chains n).homology 0 ≅ ModuleCat.of ℤ ℤ := degree_zero n
example : (chains n).homology 1 ≅ ModuleCat.of ℤ (ZMod n) := degree_one n
example : IsZero ((chains n).homology 2) := degree_two n
example : (chains n).homology 3 ≅ ModuleCat.of ℤ ℤ := degree_three n
example (k : ℕ) : IsZero ((chains n).homology (k + 4)) := degree_high n k

example : ∃ z : (chains n).cycles 1, (chains n).iCycles 1 z = gen (equator n) ∧
    (chains n).homologyπ 1 z = equatorialClass n := equatorial_representative n
example : (degree_one n).hom (equatorialClass n) = 1 := equatorial_generator n
example (i : ZMod n) : orientedSum n (sector i) = 1 := oriented_coeff i
example : ((chains n).d 3 2) (orientedSum n) = 0 := oriented_cycle n
example : ∃ z : (chains n).cycles 3, (chains n).iCycles 3 z = orientedSum n ∧
    (chains n).homologyπ 3 z = orientedClass n := oriented_representative n
example : (degree_three n).hom (orientedClass n) = 1 := oriented_generator n
