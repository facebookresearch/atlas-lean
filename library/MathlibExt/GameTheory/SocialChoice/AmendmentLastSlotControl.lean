/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.List.Permutation
import Mathlib.Tactic

/-! # Last-slot control under forward-looking amendment voting -/

@[expose] public section
namespace MathlibExt.GameTheory.AmendmentLastSlotControl

/-- **Weighted majority choice for three types of strict ballots.** With multiplicities
$u,v,w$, the orders from best to worst are $0312,1203,2031$. Thus all voters prefer zero
to three. Compare the total weight strictly preferring each of the two options, choosing
the second on equality. In the theorem there is no tie between distinct options.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, describes voting
on preference profiles. The weighted majority contest is defined here. -/
def duel (u v w : ℕ) (i j : Fin 4) : Fin 4 :=
  let ranks : Fin 3 → Fin 4 → ℕ := ![![0, 2, 3, 1],![2, 0, 1, 3],![1, 3, 0, 2]]
  let count := fun a b => (if ranks 0 a<ranks 0 b then u else 0)+
    (if ranks 1 a<ranks 1 b then v else 0) + (if ranks 2 a<ranks 2 b then w else 0)
  if count j i<count i j then i else j

/-- **The final challenger determines the winner.**
Suppose each bloc has smaller weight than the other two together. An agenda lists all
four candidates. The first two meet, then the survivor meets the third, and finally
the last. Each vote compares the eventual outcomes of its two continuations by strict
majority. If the last challenger is zero, one, two or three, the winner is respectively
two, zero, one or two, independently of the opening order. Thus the last challenger
never itself wins. Under a uniformly random agenda, the numbers of agendas electing
zero, one, two and three are six, six, twelve and zero.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' 13 December 2016 edition, Definition 13.2.1, p. 218, defines the voting
outcome. The agenda construction and comparison of continuations are proved here. -/
theorem agendas (u v w : ℕ) (hu : u < v + w) (hv : v < u + w) (hw : w < u + v) :
    let L : List (Fin 4) := [0, 1, 2, 3]; let M := duel u v w
    let future := fun (s : List (Fin 4)) =>
      let f := fun a => M (M a s[3]!) (M s[2]! s[3]!)
      M (f s[0]!) (f s[1]!)
    (∀ s ∈ L.permutations', future s=(![2, 0, 1, 2] : Fin 4 → Fin 4) s[3]!) ∧
      (∀ s ∈ L.permutations', future s≠s[3]!) ∧
      ∀ i : Fin 4, (L.permutations'.filter (fun s => decide (future s=i))).length=
        (![6, 6, 12, 0] : Fin 4 → ℕ) i := by
  intro L M future
  have same (i j : Fin 4) : M i j=duel 1 1 1 i j := by
    fin_cases i <;> fin_cases j <;> norm_num [M, duel] <;> omega
  dsimp only [future, L]; simp only [same]; decide +kernel

end MathlibExt.GameTheory.AmendmentLastSlotControl
