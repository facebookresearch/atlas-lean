/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Combinatorics.BinaryChvatalSankoff
public import CSLibExt.Combinatorics.BinaryChvatalSankoffDancikLowerBoundWanted
public import CSLibExt.Combinatorics.BinaryChvatalSankoffDancikPatersonUpperBound
public import CSLibExt.Combinatorics.BinaryChvatalSankoffLuekerUpperBound

/-!
# Catalogue bounds for the binary Chvátal–Sankoff constant

Source: Optimization Problems, `constants/31a.md`, at revision
`2c1968cd520b60f1cf3cf50749f7285e800e4e15`; Dančík (1994); Dančík and Paterson (1995);
Lueker (2009); Heineman et al., arXiv:2407.10925v1 (2024).

The terminating decimals in the requested bounds are exact rational endpoints, as in the
frozen catalogue. The catalogue's additional `0.79970` claim is explicitly AI and computer
assisted (unverified). Its proposition is recorded separately; no proof or current resolution
status is asserted. Historical computational certificates are not replayed here.

The imports above re-export the proved bounds.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.BinaryChvatalSankoffWanted

noncomputable section

/-- **Statement of Lueker's lower bound.** The proposition that the binary
Chvátal–Sankoff constant $C_{31a}$ is at least $0.788071$. -/
def luekerLowerBound : Prop :=
  (788071 : ℝ) / 1000000 ≤ C31a

/-- **Statement of the Heineman et al. lower bound.** For each $n$, let $E_n$ be the expected
length of a longest common subsequence of two independent uniformly random binary strings of
length $n$, and let $C$, the binary Chvátal–Sankoff constant, be the limit inferior of $E_n / n$
as $n \to \infty$. This is the proposition $0.792665992 \le C$.

Heineman et al. obtained this computer-assisted bound; the decimal is an exact rational endpoint. -/
def heinemanLowerBound : Prop :=
  (792665992 : ℝ) / 1000000000 ≤ C31a

/-- **Statement of the reported 2026 lower bound $0.79970$.** The proposition that the binary
Chvátal–Sankoff constant $C_{31a}$ is at least $0.79970$.

This bound was reported in 2026 as AI and computer assisted and has not been verified. -/
def sourceReportedUnverified2026LowerBound : Prop :=
  (79970 : ℝ) / 100000 ≤ C31a

/-- **Lueker's lower bound for the binary Chvátal–Sankoff constant.** For each $n$, let $E_n$ be
the expected length of a longest common subsequence of two independent uniformly random binary
strings of length $n$, and let $C$, the binary Chvátal–Sankoff constant, be the limit inferior of
$E_n / n$ as $n \to \infty$. Then $0.788071 \le C$.

Source: Lueker (2009), catalogue computer-assisted lower bound `0.788071`.
Known literature result; its proof and certificate are not supplied here. -/
theorem_wanted luekerLowerBound_wanted : luekerLowerBound

/-- **Heineman et al. lower bound for the binary Chvátal–Sankoff constant.** For each $n$, let
$E_n$ be the expected length of a longest common subsequence of two independent uniformly random
binary strings of length $n$, and let $C$, the binary Chvátal–Sankoff constant, be the limit
inferior of $E_n / n$ as $n \to \infty$. Then $0.792665992 \le C$.

Source: Heineman et al., arXiv:2407.10925v1 (2024), catalogue
computer-assisted lower bound `0.792665992`. Known literature result;
its proof and certificate are not supplied here. -/
theorem_wanted heinemanLowerBound_wanted : heinemanLowerBound

end
end MathlibExt.Combinatorics.BinaryChvatalSankoffWanted
