/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Logics.DL.DifferentialDynamicLogicSemantics

/-!
# Box and diamond for hybrid programs
-/

public section

namespace Cslib.DL

open MathlibExt.Analysis.DifferentialDynamicLogicSemanticsWanted

/-- **Box and diamond are dual in differential dynamic logic.** Assume decidable equality
of variables and interpret hybrid programs using ODE flows. For any program $\alpha$ and
formula $P$, a state satisfies $\langle\alpha\rangle P$ exactly when it satisfies
$\neg[\alpha]\neg P$, even if the state has no $\alpha$-successor.

Source: A. Platzer, *Logical Foundations of Cyber-Physical Systems*, Springer, 2018.
Background reference. -/
theorem sat_dia_iff_not_box_not_of_flow {V : Type*} [DecidableEq V]
    (α : Program V) (P : Formula V) (s : State V) :
    Sat differential_dynamic_logic_semantics.val (.dia α P) s ↔
      Sat differential_dynamic_logic_semantics.val (.not (.box α (.not P))) s :=
  sat_dia_iff_not_box_not differential_dynamic_logic_semantics.val α P s

end Cslib.DL
