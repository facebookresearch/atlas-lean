/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.BidirectedDeBruijn
public import MathlibExt.Combinatorics.Words.ReverseComplementComplete
public import Mathlib.Data.Fin.VecNotation

/-!
# Nearest-neighbor doublet counts

The ten coordinates count adjacent pairs in a linear or cyclic word, identifying each pair
with its reverse complement.
-/

@[expose] public section

namespace Domains.Biology.Biochemistry

open Cslib.Bioinformatics.Assembly.BidirectedDeBruijn (dnaComplement)
open MetaMathlibExt.ReverseComplement (rc)

/-- **Nearest-neighbor doublet counts.** Encode `A, C, G, T` by `0, 1, 2, 3 : Fin 4`, with
`A ↔ T` and `C ↔ G` complementary. For a word `w` of length `n ≥ 2`, count the pairs at
positions `i, (i + 1) mod n` for `0 ≤ i < n - 1`, including also `i = n - 1` if `cyclic`.
Each coordinate sums the counts of the distinct pairs in one reverse-complement orbit,
so a self-reverse-complementary pair contributes once per occurrence. The order is
`AA/TT, AT/TA, TA/AT, CA/GT, GT/CA, CT/GA, GA/CT, CG/GC, GC/CG, GG/CC`. After each slash
are the complements in place, not in reverse order. Only stacking counts are included.

Source: [J. SantaLucia Jr., *A unified view of polymer, dumbbell, and oligonucleotide DNA
nearest-neighbor thermodynamics* (Methods, The Rank of the Stacking Matrix; ref. 10 as cited
there)][santalucia1998unified]; [P. Licinio and J. C. O. Guerra, *Irreducible representation
for nucleotide sequence physical properties and self-consistency of nearest-neighbor dimer
sets* (Eq. 6; Double strands, Eq. 9 and surrounding discussion)][licinio2007irreducible]. -/
def nearestNeighborDoubletCounts {n : ℕ} (hn : 2 ≤ n) (w : Fin n → Fin 4) (cyclic : Bool) :
    Fin 10 → ℕ :=
  let A : Fin 4 := 0
  let C : Fin 4 := 1
  let G : Fin 4 := 2
  let T : Fin 4 := 3
  let reps : Fin 10 → Fin 2 → Fin 4 :=
    ![![A, A], ![A, T], ![T, A], ![C, A], ![G, T],
      ![C, T], ![G, A], ![C, G], ![G, C], ![G, G]]
  let starts := Finset.univ.filter fun i : Fin n => cyclic = true ∨ i.val + 1 < n
  let hn' : 0 < n := Nat.lt_of_lt_of_le (by decide : 0 < 2) hn
  let pair (i : Fin n) := ![w i, w ⟨(i.val + 1) % n, Nat.mod_lt _ hn'⟩]
  fun j => ∑ p ∈ ({reps j, rc dnaComplement (reps j)} : Finset (Fin 2 → Fin 4)),
    (starts.filter fun i => pair i = p).card

end Domains.Biology.Biochemistry
