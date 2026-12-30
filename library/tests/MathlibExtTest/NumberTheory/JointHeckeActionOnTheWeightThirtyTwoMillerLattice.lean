/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.JointHeckeActionOnTheWeightThirtyTwoMillerLattice

import Mathlib

open Polynomial

example : Irreducible (X ^ 2 - C (39960 : ℚ) * X - C 2235350016) :=
  MetaMathlibExt.joint_hecke_action_on_the_weight_thirty_two_miller_lattice.2.2.2.2.2.2.2.2.1
