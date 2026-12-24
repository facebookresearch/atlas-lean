/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.KeyTheorems.Mahaney
public import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysDefs
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysHardness
import CSLibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelaysMemNP
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.Karp.PartitionComplete

/-!
# TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS is NP-complete

* `twoMachineOpenShopEqualDelays_npComplete`: TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS is
  NP-complete.
-/

namespace MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays

/-- **TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS is NP-complete.** The decision problem TWO-MACHINE
OPEN SHOP WITH EQUAL DELAYS belongs to NP, and every decision problem $L$ in NP has a
polynomial-time many-one reduction to it.

Source: Derived here from the repository page [TWO-MACHINE OPEN SHOP WITH EQUAL DELAYS is
NP-complete](https://github.com/facebookresearch/atlas-lean/blob/4186b1c6eb1f9c2f7ff508b2ddc8a51e647ab0c9/graph/roadmap/TheoryOfComputation/np-completeness/scheduling/shop-scheduling-and-dedicated-processors/two-machine-shop-scheduling/two-machine-open-shop-equal-delays-np-co.md),
which gives no full reference for the works it credits and credits W. Yu, *The two-machine flow
shop problem with delays and the one-machine total tardiness problem*, PhD thesis, Technische
Universiteit Eindhoven (1996), Chapter 2, Appendix *The Open Shop Problem with Equal Delays*,
Theorem 5, pp. 17-18 (not read; unverified), and P. Brucker and S. Knust, *Complexity results for
scheduling problems*, Universität Osnabrück (online tables), class *Open-shop problems with
transportation delays* (not read; unverified). -/
public theorem twoMachineOpenShopEqualDelays_npComplete :
    MetaMathlibExt.Complexity.KeyTheorems.Mahaney.NPComplete twoMachineOpenShopEqualDelaysDec :=
  -- membership in NP, and NP-hardness carried from PARTITION along the reduction
  ⟨twoMachineOpenShopEqualDelays_mem_NP,
    Cslib.Complexity.NPHard.of_polyManyOneRed Partition.partition_npComplete.2
      partitionDec_polyManyOneRed_twoMachineOpenShopEqualDelays⟩

end MetaMathlibExt.Complexity.NPComplete.TwoMachineOpenShopEqualDelays
