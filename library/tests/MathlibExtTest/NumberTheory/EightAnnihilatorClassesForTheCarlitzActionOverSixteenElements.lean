/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.EightAnnihilatorClassesForTheCarlitzActionOverSixteenElements

import Mathlib

open MetaMathlibExt

example (K : Type) [Field K] [Fintype K] (h : Fintype.card K = 16) :=
  eight_annihilator_classes_for_the_carlitz_action_over_sixteen_elements K h
