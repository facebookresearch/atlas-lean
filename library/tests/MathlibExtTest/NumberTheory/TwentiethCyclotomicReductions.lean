/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.NumberTheory.TwentiethCyclotomicReductions

open MetaMathlibExt Polynomial

example (f : (ZMod 3)[X]) (h : f ∣ cyclotomic 20 (ZMod 3)) (hi : Irreducible f) :
    f.natDegree=4 := (twentieth_cyclotomic_factor_degrees 3 (by decide) (by decide)).1 f h hi
