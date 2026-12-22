/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# TQBF is PSPACE-complete

This module re-exports the proved statement `tqbf_pspace_complete` from
`CSLibExt.Complexity.KeyTheorems.TQBFPSPACEComplete`, and the definitions `EvalQBF` and `tqbfDec`
from `CSLibExt.Complexity.KeyTheorems.TQBFDefs`, along with its other imports
`Batteries.Util.ProofWanted`, `MathlibExt.Computability.Complexity`,
`MathlibExt.Computability.BinaryNatEncoding`, `CSLibExt.Computability.Complexity.Defs`,
`CSLibExt.Computability.Complexity.Classes`, and `CSLibExt.Logics.Propositional.CNF.Semantics`.

Source:
L. J. Stockmeyer and A. R. Meyer, "Word problems requiring exponential time", Proceedings of
the Fifth Annual ACM Symposium on Theory of Computing (STOC 1973), 1-9; C. H. Papadimitriou,
Computational Complexity, 1994, Theorem 7.4.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import CSLibExt.Complexity.KeyTheorems.TQBFDefs
public import CSLibExt.Complexity.KeyTheorems.TQBFPSPACEComplete

