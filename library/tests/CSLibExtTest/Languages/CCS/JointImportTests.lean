/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Cslib.Languages.CCS.Basic
public import CSLibExt.Languages.CCS.Choice

/-!
# Tests for importing both types of CCS processes

CSLib's `Cslib.CCS.Process` has restriction and process constants; the finite processes
`CSLibExt.CCS.FiniteProcess` have neither. They are different types, so each needs its own name.
This file builds only while the modules that define them can be imported together.
-/

#check Cslib.CCS.Process
#check CSLibExt.CCS.FiniteProcess

/-! Each type has its own decidable equality. -/

example {Name Constant : Type*} [DecidableEq Name] [DecidableEq Constant] :
    DecidableEq (Cslib.CCS.Process Name Constant) := inferInstance

example {Action : Type*} [DecidableEq Action] :
    DecidableEq (CSLibExt.CCS.FiniteProcess Action) := inferInstance
