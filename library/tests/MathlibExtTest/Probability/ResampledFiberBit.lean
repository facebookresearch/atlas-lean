/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.ResampledFiberBit
public meta import MathlibExt.Probability.ResampledFiberBit

open ResampledFiber
private def f (a : Bool) (x : Fin 3) := if a then x == 0 else true
#guard roundBit f false
#guard !(roundBit f true)
#guard roundBit (fun (_ : Unit) (b : Bool) => b) ()
#guard !(roundBit (fun (_ : Unit) (_ : Fin 5) => false) ())
example := comparison f (fun _ => true)
