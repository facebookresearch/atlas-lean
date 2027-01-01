/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesHardness
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDatesTwoMachineOpenShopReleaseDatesMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.SatVerifierTM

/-!
# TWO-MACHINE OPEN SHOP WITH RELEASE DATES, MAKESPAN is NP-complete
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates

/-- **TWO-MACHINE OPEN SHOP WITH RELEASE DATES, MAKESPAN is NP-complete.** The decision problem
on bitstrings belongs to NP, and every decision problem in NP reduces to it by a
polynomial-time many-one reduction.

Source: E. L. Lawler, J. K. Lenstra, and A. H. G. Rinnooy Kan, "Minimizing maximum lateness in
a two-machine open shop", Mathematics of Operations Research 6 (1981), 153-158,
doi:10.1287/moor.6.1.153; Erratum, Mathematics of Operations Research 7 (1982), 635,
doi:10.1287/moor.7.4.635.

Source: P. Brucker and S. Knust, *Complexity results for scheduling problems*, Universität
Osnabrück, table "Open-shop problems without preemption" (`O2|r_i|C_max`, minimal NP-hard in
the strong sense, credited to Lawler, Lenstra, and Rinnooy Kan 1981, 1982).

Source: M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the Theory of
NP-Completeness*, W. H. Freeman (1979), problem [SS14] OPEN-SHOP SCHEDULING (the parent
problem). -/
public theorem twoMachineOpenShopReleaseDates_npComplete :
    Cslib.Complexity.NPComplete twoMachineOpenShopReleaseDatesDec :=
  Cslib.Complexity.NPComplete.mk twoMachineOpenShopReleaseDates_mem_NP
    (Cslib.Complexity.NPHard.of_polyManyOneRed
      Cslib.Complexity.SatVerifier.Machine.cook_levin_SAT_np_complete.2
      satDec_polyManyOneRed_twoMachineOpenShopReleaseDates)

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopReleaseDates
