/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.InformationTheory.PoissonNeighborDenoising
import Mathlib.Tactic

open Finset Real InformationTheory

-- A two-atom latent rate has strictly increasing posterior mean at every count,
-- even though neither the observations nor the posterior have been rounded to a bit.
example (k : ℕ) : let r := fun b : Bool => if b then (3 : ℝ) else 1
    let H := fun j : ℕ => ∑ i, (1 / 2 : ℝ) * exp (-r i) * (r i)^j / j.factorial
    let m := fun j : ℕ => ((j + 1 : ℕ) : ℝ) * H (j + 1) / H j
    m k < m (k + 1) := by
  intro r H m
  have cert := poisson_neighbor_denoising (fun _ : Bool => (1 / 2 : ℝ)) r
    (by intros; norm_num) (by intro i; cases i <;> norm_num [r]) k
  apply lt_of_le_of_ne cert.2.2.1
  intro eq
  have bad := cert.2.2.2.mp eq true false
  norm_num [r] at bad
