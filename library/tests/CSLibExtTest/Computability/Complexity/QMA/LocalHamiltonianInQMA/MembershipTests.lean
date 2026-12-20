/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QMA.LocalHamiltonianInQMA.Membership

/-!
# Tests: the 2-local Hamiltonian problem is in QMA
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QMA.LocalHamiltonian.MembershipTests

set_option autoImplicit false

open Cslib.Complexity.Classes Cslib.Complexity.Classes.QMA
open Cslib.Complexity.Classes.QMA.LocalHamiltonian

#print axioms lhGates_polyTime
#print axioms localHam_qmaPromise

/-- The polynomial-time hypothesis of the basic verifier is discharged. -/
example : QMAPromiseWith (fun x => ((lhCompleteness x.length : ℚ) : ℝ))
    (fun x => ((lhSoundness x.length : ℚ) : ℝ)) LocalHamYes LocalHamNo :=
  localHam_qmaPromiseWith lhGates_polyTime

/-- Membership gives the standard thresholds $2/3$ and $1/3$. -/
example : QMAPromiseWith (fun _ => 2 / 3) (fun _ => 1 / 3) LocalHamYes LocalHamNo :=
  qmaPromise_iff_qmaPromiseWith.mp localHam_qmaPromise

/-- A QMA promise problem has disjoint yes- and no-instances. -/
example : Disjoint LocalHamYes LocalHamNo := localHam_qmaPromise.disjoint

end Cslib.Complexity.Classes.QMA.LocalHamiltonian.MembershipTests
