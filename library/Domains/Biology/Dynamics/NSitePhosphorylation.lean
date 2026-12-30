/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Biophysics.FutileCycleSteadyStates
public import MathlibExt.Dynamics.PolynomialNetworks.Deficiency
public import Mathlib.Data.Fin.VecNotation

/-!
# The n-site phosphorylation network

`nSitePhosphorylation` is the network of the sequential phosphorylation and dephosphorylation of a
substrate with `n` sites, with numbered species and complexes, and its mass-action vector field.
The rate constants are those of `FutileCycleSteadyStates`.
-/

@[expose] public section

open MathlibExt.Biology.Dynamics.ComplexBalanced (ReactionNetwork)
open WantedExt.Biology.Biophysics.FutileCycleSteadyStatesWanted (Rates)

namespace Domains.Biology.Dynamics

/-- **The n-site phosphorylation network** and its mass-action vector field. For
$i = 0, \dots, n-1$ the network has the six reactions

$$S_i+E \xrightarrow{k_{\mathrm{on}_i}} ES_i,\quad
ES_i \xrightarrow{k_{\mathrm{off}_i}} S_i+E,\quad
ES_i \xrightarrow{k_{\mathrm{cat}_i}} S_{i+1}+E,$$

$$S_{i+1}+F \xrightarrow{l_{\mathrm{on}_i}} FS_{i+1},\quad
FS_{i+1} \xrightarrow{l_{\mathrm{off}_i}} S_{i+1}+F,\quad
FS_{i+1} \xrightarrow{l_{\mathrm{cat}_i}} S_i+F.$$

All $6n$ rate constants $\kappa$ are strictly positive.

The $3n+3$ species are ordered as
$S_0, \dots, S_n, ES_0, \dots, ES_{n-1}, FS_1, \dots, FS_n, E, F$. The $4n+2$ complexes are numbered
by $y_j = S_{j-1}+E$, $y_{n+j+1} = ES_{j-1}$, $y_{2n+j+2} = S_j+F$ and $y_{3n+j+2} = FS_j$ for
$1 \le j \le n$, with $y_{n+1} = S_n+E$ and $y_{2n+2} = S_0+F$, and $y_a$ also denotes the vector of
species multiplicities of the complex. In the Lean code both numberings start at $0$.

The value is the pair of the network and its mass-action vector field on $\mathbb{R}^{3n+3}$ with
rate constants $\kappa$. The source takes $n \ge 1$. For $n = 0$ there are no reactions.

Source: [M. Pérez Millán, A. Dickenstein, A. Shiu and C. Conradi, *Chemical reaction systems with
toric steady states*, Bull. Math. Biol. 74 (2012), 1027–1065
(Section 4.1)][perezMillan2012toric]. -/
noncomputable def nSitePhosphorylation {n : ℕ}
    (κ : {κ : Rates n // ∀ i, 0 < κ.kon i ∧ 0 < κ.koff i ∧ 0 < κ.kcat i ∧
      0 < κ.lon i ∧ 0 < κ.loff i ∧ 0 < κ.lcat i}) :
    ReactionNetwork (Fin (3 * n + 3)) (Fin n × Fin 6) ×
      ((Fin (3 * n + 3) → ℝ) → Fin (3 * n + 3) → ℝ) :=
  (network n, (network n).massActionField (rate κ))
where
  /-- The number of the substrate form `S_i`. -/
  S {n : ℕ} (i : Fin (n + 1)) : Fin (3 * n + 3) := ⟨i, by omega⟩
  /-- The number of the kinase complex `ES_i`. -/
  ES {n : ℕ} (i : Fin n) : Fin (3 * n + 3) := ⟨n + 1 + i, by omega⟩
  /-- The number of the phosphatase complex `FS_{i+1}`. -/
  FS {n : ℕ} (i : Fin n) : Fin (3 * n + 3) := ⟨2 * n + 1 + i, by omega⟩
  /-- The number of the kinase `E`. -/
  E (n : ℕ) : Fin (3 * n + 3) := ⟨3 * n + 1, by omega⟩
  /-- The number of the phosphatase `F`. -/
  F (n : ℕ) : Fin (3 * n + 3) := ⟨3 * n + 2, by omega⟩
  /-- The species multiplicities of the complex `y_{a+1}`. -/
  complex {n : ℕ} (a : Fin (4 * n + 2)) : Fin (3 * n + 3) → ℕ :=
    if _ : a.val < n + 1 then Pi.single (S ⟨a, by omega⟩) 1 + Pi.single (E n) 1
    else if _ : a.val < 2 * n + 1 then Pi.single (ES ⟨a - (n + 1), by omega⟩) 1
    else if _ : a.val < 3 * n + 2 then
      Pi.single (S ⟨a - (2 * n + 1), by omega⟩) 1 + Pi.single (F n) 1
    else Pi.single (FS ⟨a - (3 * n + 2), by omega⟩) 1
  /-- The number of the source complex of a reaction, in the order `kon`, `koff`, `kcat`, `lon`,
  `loff`, `lcat` of the rate constants. -/
  source {n : ℕ} (r : Fin n × Fin 6) : Fin (4 * n + 2) :=
    ![⟨r.1, by omega⟩, ⟨n + 1 + r.1, by omega⟩, ⟨n + 1 + r.1, by omega⟩,
      ⟨2 * n + 2 + r.1, by omega⟩, ⟨3 * n + 2 + r.1, by omega⟩, ⟨3 * n + 2 + r.1, by omega⟩] r.2
  /-- The number of the product complex of a reaction, in the same order. -/
  target {n : ℕ} (r : Fin n × Fin 6) : Fin (4 * n + 2) :=
    ![⟨n + 1 + r.1, by omega⟩, ⟨r.1, by omega⟩, ⟨r.1 + 1, by omega⟩,
      ⟨3 * n + 2 + r.1, by omega⟩, ⟨2 * n + 2 + r.1, by omega⟩, ⟨2 * n + 1 + r.1, by omega⟩] r.2
  /-- The network. -/
  network (n : ℕ) : ReactionNetwork (Fin (3 * n + 3)) (Fin n × Fin 6) :=
    ⟨fun r => complex (source r), fun r => complex (target r)⟩
  /-- The rate constant of each reaction. -/
  rate {n : ℕ} (κ : Rates n) (r : Fin n × Fin 6) : ℝ :=
    ![κ.kon r.1, κ.koff r.1, κ.kcat r.1, κ.lon r.1, κ.loff r.1, κ.lcat r.1] r.2

end Domains.Biology.Dynamics
