/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.UniformParseSubstitutionQuotient
public meta import CSLibExt.Computability.Languages.UniformParseSubstitutionQuotient

open TreeDiv BinaryTree
private def twig := node () nil nil
private def skew := node () twig nil
#guard divide twig (fill twig skew) == some skew
#guard divide twig skew == none
#guard divide nil skew == some skew
#guard divide skew skew == some nil
#guard divide (fill twig skew) (fill twig (fill skew twig)) == some twig
#guard divide (fill skew twig) (fill twig (fill skew twig)) == none
