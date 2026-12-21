/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.RandomizedLogSpace
public import WantedExt.Complexity.KeyTheorems.USTCONInLWanted

@[expose] public section

namespace Cslib.Complexity.Classes

/-- **Undirected connectivity is in randomized logarithmic space.** Given a finite undirected
graph and two of its vertices, connectivity of the vertices can be decided in logarithmic work
space and polynomial time with one-sided error: disconnected pairs are always rejected and
connected pairs are accepted with probability at least $2/3$.

Source: L. Trevisan, Berkeley CS278, Lecture 8 (2008-02-21),
<https://lucatrevisan.github.io/cs278-08/lecture08.pdf>, §2, Theorem 1 and the preceding error
convention; S. Arora and B. Barak, [*Computational Complexity: A Modern
Approach*](https://theory.cs.princeton.edu/complexity/book.pdf), web draft of 8 January 2007,
Theorem 7.22, p. 130. -/
public theorem_wanted ustcon_mem_rl : MetaMathlibExt.Complexity.KeyTheorems.USTCONInL.ustconDec ∈ RL

end Cslib.Complexity.Classes
