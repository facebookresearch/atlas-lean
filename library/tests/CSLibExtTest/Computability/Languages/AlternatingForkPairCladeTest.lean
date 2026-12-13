/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.Languages.AlternatingForkPairCladeTest
public meta import CSLibExt.Computability.Languages.AlternatingForkPairCladeTest

open ForkClade TreeFrontier.Shape
#guard pair (fork (fork leaf leaf) leaf) false (.inl (.inl ())) (.inl (.inr ()))
#guard !(pair (fork (fork leaf leaf) leaf) false (.inl (.inl ())) (.inr ()))
