/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Linarith

/-!
# Ising Cardy boundary coefficients and boundary entropy

Finite Ising modular data determine Cardy multiplicities, annulus agreement and boundary entropy.

## i. Overview

The critical Ising model has three primary labels, ordered as identity, energy and spin.
We prescribe its real modular S matrix and form the Cardy boundary coefficients
`S[a,i] / sqrt(S[0,i])`. The three boundary conditions are fixed positive, fixed negative
and free, with primary labels identity, energy and spin respectively.
These names use the derived finite-data convention in `boundaryLabel`.

The annulus expressions in this module are finite linear combinations of arbitrary real
character values. They express the algebraic Cardy consistency calculation, without a
construction of characters, Ishibashi states, a Hilbert-space trace or a lattice scaling limit.
Boundary entropy is the logarithm of the vacuum coefficient of the prescribed Cardy data.

## ii. Key results

- `sMatrix` : the explicit three-primary Ising modular matrix
- `cardyCoefficient` : normalized boundary coefficients
- `closedAnnulus` and `openAnnulus` : finite closed- and open-channel expressions
- `closedAnnulus_eq_openAnnulus` : exact finite Cardy consistency for all character values
- `verlinde_formula` : the explicit nonnegative integer fusion table from the finite S sum
- `boundaryG_fixedPlus`, `boundaryG_fixedMinus`, `boundaryG_free` : derived vacuum g factors
- `boundaryEntropy_gap` : the free/fixed entropy gap `log 2 / 2`

## iii. Table of contents

- A. Ising modular and boundary data
- B. Finite annulus expressions and entropy
- C. Modular and Cardy consistency
- D. Vacuum g factors and entropy

## iv. References

- [J. Cardy, *Boundary Conformal Field Theory*
  ((39)–(48), pp.12–13; (50)–(51), p.14)][cardy2004boundary-v2]
- [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary flow*
  (§4.3, (52), p.13)][konechny2004isingboundary-v1]
-/

@[expose] public section

open scoped BigOperators

namespace ConformalFieldTheory.IsingBoundary

/-! ## A. Ising modular and boundary data -/

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin.

Source: [J. Cardy, *Boundary Conformal Field Theory* (§3.0.1, (42), p.
13)][cardy2004boundary-v2] supplies the three conformal weights. The finite index encoding
is prescribed here. -/
abbrev Primary := Fin 3

/-- The finite type $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ of formal Ising
boundary names, with primary assignment $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$, where $0,1,2$ denote identity, energy
and spin. No lattice boundary state is constructed by this type.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((43)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the coefficients. The boundary-name assignment is
derived here: the spin-labelled state alone has vacuum coefficient $1$, matching free entropy
$0$ in [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1]. The
fixed-sign assignment is a convention. It differs from the boundary-condition reading on p. 14. -/
inductive BoundaryCondition
  | fixedPlus
  | fixedMinus
  | free
  deriving DecidableEq

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. Let
$A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be the formal boundary names and
$\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$, $\ell(\mathrm{fixedMinus})=1$,
$\ell(\mathrm{free})=2$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((43)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the coefficients. The boundary-name assignment is
derived here: the spin-labelled state alone has vacuum coefficient $1$, matching free entropy
$0$ in [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1]. The
fixed-sign assignment is a convention. It differs from the boundary-condition reading on p. 14. -/
def boundaryLabel : BoundaryCondition → Primary
  | .fixedPlus => 0
  | .fixedMinus => 1
  | .free => 2

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((42), p. 13)][cardy2004boundary-v2]. -/
noncomputable def sMatrix : Primary → Primary → ℝ :=
  !![1 / 2, 1 / 2, 1 / Real.sqrt 2;
     1 / 2, 1 / 2, -(1 / Real.sqrt 2);
     1 / Real.sqrt 2, -(1 / Real.sqrt 2), 0]

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. This defines the real
normalized coefficient $B_{ai}$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37)–(40), p. 12; (42)–(45), p.
13)][cardy2004boundary-v2] supplies the Cardy condition and coefficients. The index orientation
agrees using the symmetry of $S$; the finite algebraic check is derived here. -/
noncomputable def cardyCoefficient (a : BoundaryCondition) (i : Primary) : ℝ :=
  sMatrix (boundaryLabel a) i / Real.sqrt (sMatrix 0 i)

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The
multiplicity $N_{ab}^k\in\mathbb N$ is the coefficient of $k$ in the symmetric product table on
$P$ with unit $0$, $1\cdot1=0$, $1\cdot2=2$, and $2\cdot2=0+1$. This definition gives
$N_{ab}^k$ for every $a,b,k\in P$; all unlisted coefficients are zero.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((46)–(48), p. 13)][cardy2004boundary-v2]
gives the three nontrivial products. The full symmetric table with vacuum unit is prescribed
here and checked by the finite Verlinde identity. -/
def fusionMultiplicity (a b k : Primary) : ℕ :=
  if a = 0 then if b = k then 1 else 0
  else if b = 0 then if a = k then 1 else 0
  else if a = 1 ∧ b = 1 then if k = 0 then 1 else 0
  else if a = 2 ∧ b = 2 then if k = 2 then 0 else 1
  else if k = 2 then 1 else 0

/-! ## B. Finite annulus expressions and entropy -/

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. For arbitrary real values
$\chi:P\to\mathbb R$, define $C_{ab}(\chi)=\sum_{i\in P}B_{ai}B_{bi}\sum_{k\in P}S_{ik}\chi_k$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37), p. 12)][cardy2004boundary-v2]
supplies the closed/open coefficient condition. This finite character-value expression is
derived here; analytic characters and a Hilbert-space trace are separate constructions. -/
noncomputable def closedAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) : ℝ :=
  ∑ i, cardyCoefficient a i * cardyCoefficient b i * (∑ k, sMatrix i k * χ k)

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. Let
$A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be the formal boundary names and
$\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$, $\ell(\mathrm{fixedMinus})=1$,
$\ell(\mathrm{free})=2$. The multiplicity $N_{ab}^k\in\mathbb N$ is the coefficient of $k$ in
the symmetric product table on $P$ with unit $0$, $1\cdot1=0$, $1\cdot2=2$, and $2\cdot2=0+1$.
For arbitrary $\chi:P\to\mathbb R$, define $O_{ab}(\chi)=\sum_{k\in
P}N_{\ell(a)\ell(b)}^k\chi_k$. This is a finite real expression using the prescribed integer
table.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37), (41), pp.
12–13)][cardy2004boundary-v2] supplies the multiplicity condition. The finite expression is
derived here; no analytic character or trace is constructed. -/
noncomputable def openAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) : ℝ :=
  ∑ k, (fusionMultiplicity (boundaryLabel a) (boundaryLabel b) k : ℝ) * χ k

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((50)–(51), p. 14)][cardy2004boundary-v2]
identifies the vacuum amplitude underlying boundary entropy. This definition uses the
prescribed finite coefficients rather than a constructed boundary state. -/
noncomputable def boundaryG (a : BoundaryCondition) : ℝ := cardyCoefficient a 0

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. The boundary entropy of these finite data is $s_a=\log
g_a$, with the real natural logarithm.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((51), p. 14)][cardy2004boundary-v2]
defines boundary entropy as the log of the vacuum amplitude. This definition applies that
normalization to the prescribed finite coefficients. -/
noncomputable def boundaryEntropy (a : BoundaryCondition) : ℝ := Real.log (boundaryG a)

/-! ## C. Modular and Cardy consistency -/

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. For every $a,b\in P$, $S_{ab}=S_{ba}$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((42), p. 13)][cardy2004boundary-v2]
supplies the displayed matrix. The stated algebraic property of these finite data is derived
here. -/
lemma sMatrix_symm (a b : Primary) : sMatrix a b = sMatrix b a := by
  fin_cases a <;> fin_cases b <;> rfl

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. For every $i\in P$, the vacuum row is strictly positive: $S_{0i}>0$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((42), p. 13)][cardy2004boundary-v2]
supplies the displayed matrix. The stated algebraic property of these finite data is derived
here. -/
lemma sMatrix_vacuum_pos (i : Primary) : 0 < sMatrix 0 i := by
  fin_cases i <;> norm_num [sMatrix]

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. For every $a,b\in P$, $\sum_{i\in P}S_{ai}S_{ib}=\delta_{ab}$, where
$\delta_{ab}=1$ if $a=b$ and is zero otherwise.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((42), p. 13)][cardy2004boundary-v2]
supplies the displayed matrix. The stated algebraic property of these finite data is derived
here. -/
theorem sMatrix_involution (a b : Primary) :
    (∑ i, sMatrix a i * sMatrix i b) = if a = b then 1 else 0 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases a <;> fin_cases b <;> norm_num [sMatrix, Fin.sum_univ_three] <;>
    field_simp [hn] <;> nlinarith

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. The multiplicity $N_{ab}^k\in\mathbb N$ is the coefficient of $k$ in
the symmetric product table on $P$ with unit $0$, $1\cdot1=0$, $1\cdot2=2$, and $2\cdot2=0+1$.
For every $a,b,k\in P$, $\sum_{i\in P}S_{ai}S_{bi}S_{ki}/S_{0i}=N_{ab}^k$, with the natural
multiplicity viewed as a real number.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((41)–(48), pp.
12–13)][cardy2004boundary-v2] gives the Verlinde condition, matrix and fusion products. This
exact real finite-data identity is checked here. -/
theorem verlinde_formula (a b k : Primary) :
    (∑ i, sMatrix a i * sMatrix b i * sMatrix k i / sMatrix 0 i) =
      (fusionMultiplicity a b k : ℝ) := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  fin_cases a <;> fin_cases b <;> fin_cases k <;>
    norm_num [sMatrix, fusionMultiplicity, Fin.sum_univ_three] <;>
    field_simp [hn] <;> nlinarith

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. For every $a,b\in A$ and $i\in
P$, $B_{ai}B_{bi}=S_{\ell(a),i}S_{\ell(b),i}/S_{0i}$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37)–(40), p. 12; (42)–(45), p.
13)][cardy2004boundary-v2] supplies the Cardy condition and coefficients. The index orientation
agrees using the symmetry of $S$; the finite algebraic check is derived here. -/
lemma cardyCoefficient_mul (a b : BoundaryCondition) (i : Primary) :
    cardyCoefficient a i * cardyCoefficient b i =
      sMatrix (boundaryLabel a) i * sMatrix (boundaryLabel b) i / sMatrix 0 i := by
  unfold cardyCoefficient
  rw [div_mul_div_comm, Real.mul_self_sqrt (le_of_lt (sMatrix_vacuum_pos i))]

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The multiplicity
$N_{ab}^k\in\mathbb N$ is the coefficient of $k$ in the symmetric product table on $P$ with
unit $0$, $1\cdot1=0$, $1\cdot2=2$, and $2\cdot2=0+1$. For every $a,b\in A$ and $k\in P$,
$\sum_{i\in P}B_{ai}B_{bi}S_{ik}=N_{\ell(a)\ell(b)}^k$, with the multiplicity viewed as real.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37)–(40), p. 12; (42)–(45), p.
13)][cardy2004boundary-v2] supplies the Cardy condition and coefficients. The index orientation
agrees using the symmetry of $S$; the finite algebraic check is derived here. -/
theorem cardy_consistency (a b : BoundaryCondition) (k : Primary) :
    (∑ i, cardyCoefficient a i * cardyCoefficient b i * sMatrix i k) =
      (fusionMultiplicity (boundaryLabel a) (boundaryLabel b) k : ℝ) := by
  simp_rw [cardyCoefficient_mul]
  calc
    _ = ∑ i, sMatrix (boundaryLabel a) i * sMatrix (boundaryLabel b) i *
        sMatrix k i / sMatrix 0 i := by
      apply Finset.sum_congr rfl
      intro i _
      rw [sMatrix_symm i k]
      ring
    _ = _ := verlinde_formula _ _ _

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The multiplicity
$N_{ab}^k\in\mathbb N$ is the coefficient of $k$ in the symmetric product table on $P$ with
unit $0$, $1\cdot1=0$, $1\cdot2=2$, and $2\cdot2=0+1$. For arbitrary real $\chi:P\to\mathbb R$
and $a,b\in A$, $\sum_i B_{ai}B_{bi}\sum_k S_{ik}\chi_k=\sum_k N_{\ell(a)\ell(b)}^k\chi_k$.
This is a finite algebraic identity, without constructing analytic characters or a trace.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((37)–(40), p. 12; (42)–(45), p.
13)][cardy2004boundary-v2] supplies the Cardy condition and coefficients. The index orientation
agrees using the symmetry of $S$; the finite algebraic check is derived here. -/
theorem closedAnnulus_eq_openAnnulus (a b : BoundaryCondition) (χ : Primary → ℝ) :
    closedAnnulus a b χ = openAnnulus a b χ := by
  unfold closedAnnulus openAnnulus
  calc
    _ = ∑ k, (∑ i, cardyCoefficient a i * cardyCoefficient b i * sMatrix i k) * χ k := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring
    _ = _ := by simp_rw [cardy_consistency]

/-! ## D. Vacuum g factors and entropy -/

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. For the fixed-positive name,
$g_{\mathrm{fixedPlus}}=1/\sqrt2$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((43)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the coefficients. The boundary-name assignment is
derived here: the spin-labelled state alone has vacuum coefficient $1$, matching free entropy
$0$ in [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1]. The
fixed-sign assignment is a convention. It differs from the boundary-condition reading on p. 14. -/
theorem boundaryG_fixedPlus : boundaryG .fixedPlus = 1 / Real.sqrt 2 := by
  have hs : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [boundaryG, cardyCoefficient, boundaryLabel, sMatrix, Real.sqrt_div]
  field_simp [hn]
  nlinarith

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. For the fixed-negative name,
$g_{\mathrm{fixedMinus}}=1/\sqrt2$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((43)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the coefficients. The boundary-name assignment is
derived here: the spin-labelled state alone has vacuum coefficient $1$, matching free entropy
$0$ in [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1]. The
fixed-sign assignment is a convention. It differs from the boundary-condition reading on p. 14. -/
theorem boundaryG_fixedMinus : boundaryG .fixedMinus = 1 / Real.sqrt 2 := by
  exact boundaryG_fixedPlus

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. For the free name, $g_{\mathrm{free}}=1$.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((43)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the coefficients. The boundary-name assignment is
derived here: the spin-labelled state alone has vacuum coefficient $1$, matching free entropy
$0$ in [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1]. The
fixed-sign assignment is a convention. It differs from the boundary-condition reading on p. 14. -/
theorem boundaryG_free : boundaryG .free = 1 := by
  have hn : Real.sqrt 2 ≠ 0 := ne_of_gt (Real.sqrt_pos.2 (by norm_num))
  norm_num [boundaryG, cardyCoefficient, boundaryLabel, sMatrix, Real.sqrt_div, hn]

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. For every $a\in A$, $g_a>0$. This concerns the
prescribed finite vacuum coefficients.

Source: [J. Cardy, *Boundary Conformal Field Theory* ((42)–(45), pp.
13–14)][cardy2004boundary-v2] supplies the matrix and coefficients. Positivity of these
prescribed finite vacuum coefficients is derived here. -/
lemma boundaryG_pos (a : BoundaryCondition) : 0 < boundaryG a := by
  cases a <;> simp only [boundaryG_fixedPlus, boundaryG_fixedMinus, boundaryG_free] <;>
    positivity

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. The boundary entropy of these finite data is $s_a=\log
g_a$, with the real natural logarithm. For the fixed-positive name,
$s_{\mathrm{fixedPlus}}=-\frac12\log2$.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1] gives free
entropy $0$ and fixed entropy $-\frac12\log2$.
The named-boundary interpretation and algebraic computation for the prescribed finite Cardy
data are derived here. -/
theorem boundaryEntropy_fixedPlus : boundaryEntropy .fixedPlus = -Real.log 2 / 2 := by
  rw [boundaryEntropy, boundaryG_fixedPlus]
  rw [one_div, Real.log_inv, Real.log_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  ring

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. The boundary entropy of these finite data is $s_a=\log
g_a$, with the real natural logarithm. For the fixed-negative name,
$s_{\mathrm{fixedMinus}}=-\frac12\log2$.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1] gives free
entropy $0$ and fixed entropy $-\frac12\log2$.
The named-boundary interpretation and algebraic computation for the prescribed finite Cardy
data are derived here. -/
theorem boundaryEntropy_fixedMinus : boundaryEntropy .fixedMinus = -Real.log 2 / 2 := by
  rw [boundaryEntropy, boundaryG_fixedMinus, one_div, Real.log_inv,
    Real.log_sqrt (by norm_num : 0 ≤ (2 : ℝ))]
  ring

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. The boundary entropy of these finite data is $s_a=\log
g_a$, with the real natural logarithm. For the free name, $s_{\mathrm{free}}=0$.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1] gives free
entropy $0$ and fixed entropy $-\frac12\log2$.
The named-boundary interpretation and algebraic computation for the prescribed finite Cardy
data are derived here. -/
theorem boundaryEntropy_free : boundaryEntropy .free = 0 := by
  simp [boundaryEntropy, boundaryG_free]

/-- Let $P=\{0,1,2\}$ be the Ising primary indices, ordered as identity, energy and spin. The real
matrix is $S=\bigl((1/2,1/2,1/\sqrt2),(1/2,1/2,-1/\sqrt2),(1/\sqrt2,-1/\sqrt2,0)\bigr)$, where
the triples are its rows. Let $A=\{\mathrm{fixedPlus},\mathrm{fixedMinus},\mathrm{free}\}$ be
the formal boundary names and $\ell:A\to P$ satisfy $\ell(\mathrm{fixedPlus})=0$,
$\ell(\mathrm{fixedMinus})=1$, $\ell(\mathrm{free})=2$. For $a\in A$ and $i\in P$, define
$B_{ai}=S_{\ell(a),i}/\sqrt{S_{0i}}$, with the real square root. The vacuum coefficient of the
prescribed finite data is $g_a=B_{a0}$. The boundary entropy of these finite data is $s_a=\log
g_a$, with the real natural logarithm. Both
$s_{\mathrm{free}}-s_{\mathrm{fixedPlus}}=\frac12\log2$ and
$s_{\mathrm{free}}-s_{\mathrm{fixedMinus}}=\frac12\log2$ hold. This compares the prescribed
coefficients and does not construct an RG flow.

Source: [A. Konechny, *Ising model with a boundary magnetic field - an example of a boundary
flow* (§4.3, (52) and the following sentence, p. 13)][konechny2004isingboundary-v1] gives free
entropy $0$ and fixed entropy $-\frac12\log2$.
The named-boundary interpretation and algebraic computation for the prescribed finite Cardy
data are derived here. The subtraction giving the gap is derived here. -/
theorem boundaryEntropy_gap :
    boundaryEntropy .free - boundaryEntropy .fixedPlus = Real.log 2 / 2 ∧
    boundaryEntropy .free - boundaryEntropy .fixedMinus = Real.log 2 / 2 := by
  rw [boundaryEntropy_free, boundaryEntropy_fixedPlus, boundaryEntropy_fixedMinus]
  constructor <;> ring

end ConformalFieldTheory.IsingBoundary
