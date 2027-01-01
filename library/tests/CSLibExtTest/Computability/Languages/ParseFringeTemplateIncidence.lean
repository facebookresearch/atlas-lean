/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.ParseFringeTemplateIncidence
public meta import CSLibExt.Computability.Languages.ParseFringeTemplateIncidence

open FringeCount BinaryTree
private def twig := node () nil nil
#guard sites twig (node () twig twig) == {[false],[true]}
#guard sites twig twig == {[]}
#guard (sites nil (node () twig nil)).card == 3
example : (∑ t ∈ treesOfNumNodesEq (2+twig.numNodes),(sites twig t).card)=6 :=
  (total twig 2).2.trans (by rw [catalan_two])
