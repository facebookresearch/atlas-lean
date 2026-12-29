/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

/-!
# Regulation of gene expression by a protein

The three ways in which a protein acts on the expression of a gene. The type is shared by the
models of gene networks and of autoregulated genes.
-/

@[expose] public section

namespace Domains.Biology

/-- **Regulation of gene expression.** A protein leaves the expression of a gene unchanged,
activates it or represses it. -/
inductive GeneRegulation
  /-- The protein does not act on the gene. -/
  | none
  /-- The protein activates the gene. -/
  | activation
  /-- The protein represses the gene. -/
  | repression
  deriving DecidableEq

end Domains.Biology
