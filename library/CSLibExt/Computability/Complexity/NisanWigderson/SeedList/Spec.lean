/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.NisanWigderson.Bits
public import CSLibExt.Computability.Complexity.NisanWigdersonDesignSpec
public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Fintype.Fin

/-!
# The Nisan–Wigderson seed list on bit masks

A reformulation of `Cslib.Complexity.NisanWigderson.seedList` in which every block of the greedy
design is kept as its bit mask of length $d$ instead of a finite set: the greedy search scans the
masks of $0, 1, \dots, 2^d - 1$, compares masks bit by bit, and a block is read off a seed by
keeping the seed bits at the positions where the mask is true (`seedList_eq`). This is the form
computed by the polynomial-time machine of
`CSLibExt.Computability.Complexity.NisanWigderson.SeedList`.

## References

* [S. Arora and B. Barak, *Computational Complexity: A Modern Approach* (§16.2,
  Definition 16.16)][arora2007complexity]
* [S. Vadhan, *Pseudorandomness* (§7.4.2, Construction 7.23)][vadhan2012pseudorandomness]
-/

@[expose] public section

namespace Cslib.Complexity.NisanWigderson.SeedList

open Cslib.NisanWigdersonDesign

set_option autoImplicit false

/-- **Common true bits.** The number of positions $i$ at which both $u_i$ and $v_i$ are true. -/
def andCount (u v : List Bool) : ℕ := (List.zipWith (· && ·) u v).count true

/-- **Bits selected by a mask.** The bits $w_i$ at the positions $i$ where the mask $m$ is true,
in increasing order of $i$. -/
def selectBits (m w : List Bool) : List Bool :=
  (List.zipWith (fun a b => if a then [b] else []) m w).flatten

/-- **Greedy test on masks.** The mask of $k$ (its $d$ low bits) passes against the accepted masks
when it has exactly $\ell$ true bits and shares at most $a$ true bits with every accepted mask. -/
def maskOk (d ℓ a : ℕ) (acc : List (List Bool)) (k : ℕ) : Bool :=
  decide ((natBits d k).count true = ℓ) && acc.all fun m => decide (andCount (natBits d k) m ≤ a)

/-- **Greedy step on masks.** Append the mask of $k$ when it passes the greedy test. -/
def maskStep (d ℓ a : ℕ) (acc : List (List Bool)) (k : ℕ) : List (List Bool) :=
  if maskOk d ℓ a acc k then acc ++ [natBits d k] else acc

/-- **Accepted masks.** The masks accepted by the greedy search over $k = 0, \dots, 2^d - 1$. -/
def accMasks (d ℓ a : ℕ) : List (List Bool) := (List.range (2 ^ d)).foldl (maskStep d ℓ a) []

/-- **Block of a mask.** The positions $i < d$ at which the mask $m$ is true. -/
def blk (d : ℕ) (m : List Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i => m.getD i.val false = true

private theorem blk_natBits (d k : ℕ) : blk d (natBits d k) = blockFromMask d k := by
  ext i
  simp [blk, blockFromMask, natBits, List.getD_eq_getElem?_getD]

private theorem zipWith_ofFn {β γ : Type} (op : Bool → β → γ) : ∀ {d : ℕ} (f : Fin d → Bool)
    (g : Fin d → β), List.zipWith op (List.ofFn f) (List.ofFn g) = List.ofFn fun i => op (f i) (g i)
  | 0, _, _ => rfl
  | d + 1, f, g => by
    simp [List.ofFn_succ, zipWith_ofFn op (fun i : Fin d => f i.succ) (fun i => g i.succ)]

/-- **Intersection of mask blocks.** The intersection of the blocks of the masks $k$ and $k'$ of
length $d$ is the set of positions $i < d$ at which both $k$ and $k'$ have bit $1$. -/
theorem blockFromMask_inter (d k k' : ℕ) :
    blockFromMask d k ∩ blockFromMask d k' =
      Finset.univ.filter fun i : Fin d => (k.testBit i.val && k'.testBit i.val) = true := by
  ext i
  simp [blockFromMask]

private theorem card_inter_blockFromMask (d k k' : ℕ) :
    (blockFromMask d k ∩ blockFromMask d k').card = andCount (natBits d k) (natBits d k') := by
  rw [blockFromMask_inter, card_filter_eq_count, andCount, natBits, natBits, zipWith_ofFn]

private theorem map_filter_finRange : ∀ {d : ℕ} (f g : Fin d → Bool),
    ((List.finRange d).filter f).map g = (List.ofFn fun i => if f i then [g i] else []).flatten
  | 0, _, _ => rfl
  | d + 1, f, g => by
    have ih := map_filter_finRange (fun i : Fin d => f i.succ) (fun i => g i.succ)
    rw [List.finRange_succ, List.filter_cons, List.ofFn_succ, List.flatten_cons]
    cases f 0 <;> simp [List.filter_map, List.map_map, Function.comp_def, ih]

/-- **Sorting a filter of `Fin d`.** The elements $i < d$ with $f(i)$ true, sorted, are the entries
of `List.finRange d` with $f(i)$ true. -/
theorem sort_filter_univ {d : ℕ} (f : Fin d → Bool) :
    (Finset.univ.filter fun i => f i = true).sort (· ≤ ·) = (List.finRange d).filter f := by
  apply List.Pairwise.eq_of_mem_iff (r := (· < ·))
  · exact List.sortedLT_iff_pairwise.mp (Finset.sortedLT_sort _)
  · exact (List.sortedLT_iff_pairwise.mp (List.sortedLT_finRange d)).filter _
  · intro a
    simp

private theorem sort_blockFromMask_map (d k z : ℕ) :
    ((blockFromMask d k).sort (· ≤ ·)).map (fun i : Fin d => z.testBit i.val) =
      selectBits (natBits d k) (natBits d z) := by
  rw [blockFromMask, sort_filter_univ (fun i : Fin d => k.testBit i.val), map_filter_finRange,
    selectBits, natBits, natBits, zipWith_ofFn]

/-- **Accepted masks are low bits of numbers.** Every mask accepted by the greedy search on masks
over any list of numbers is the list of the $d$ low bits of some number. -/
theorem mem_foldl_maskStep (d ℓ a : ℕ) (ks : List ℕ) :
    ∀ m ∈ ks.foldl (maskStep d ℓ a) [], ∃ k, m = natBits d k :=
  mem_foldl_greedyMaskStep ℓ a (natBits d) (List.count true) andCount ks [] (by simp)

/-- **The greedy design on masks.** The greedy design is the list of the blocks of the first
$\lfloor (2^a)^{1/10} \rfloor$ accepted masks, and every accepted mask is the list of the $d$ low
bits of some number. -/
theorem greedyDesign_eq (d ℓ a : ℕ) :
    greedyDesign d ℓ a = ((accMasks d ℓ a).map (blk d)).take (Nat.nthRoot 10 (2 ^ a)) ∧
      ∀ m ∈ accMasks d ℓ a, ∃ k, m = natBits d k :=
  ⟨greedyDesign_eq_greedyMasks d ℓ a (natBits d) (blk d) (List.count true) andCount
      (blk_natBits d) (fun k => (card_blockFromMask d k).symm)
      (fun k k' => (card_inter_blockFromMask d k k').symm),
    mem_foldl_maskStep d ℓ a _⟩

/-- **The seed list on masks.** The seed list equals the list, over seeds $z < 2^d$, of the table
entries indexed by the bits of $z$ selected by each of the first $\min(p(n), r)$ accepted masks,
where $r = \lfloor (2^a)^{1/10} \rfloor$ and $n$, $\ell$, $a$, $d$ are as in the definition. -/
theorem seedList_eq (α D : ℕ) (p : Polynomial ℕ) (x t : List Bool) :
    seedList α D p x t =
      (List.range (2 ^ min (10 * (Nat.log 2 t.length) ^ 2 / (α * (Nat.log 2 x.length + 1)) + 1)
          (D * (Nat.log 2 x.length + 1)))).map fun z =>
        ((accMasks (min (10 * (Nat.log 2 t.length) ^ 2 / (α * (Nat.log 2 x.length + 1)) + 1)
            (D * (Nat.log 2 x.length + 1))) (Nat.log 2 t.length)
            (α * (Nat.log 2 x.length + 1))).take
          (min (p.eval x.length) (Nat.nthRoot 10 (2 ^ (α * (Nat.log 2 x.length + 1)))))).map
          fun m => t.getD (bitsToNat (selectBits m (natBits
            (min (10 * (Nat.log 2 t.length) ^ 2 / (α * (Nat.log 2 x.length + 1)) + 1)
              (D * (Nat.log 2 x.length + 1))) z))) false := by
  unfold seedList
  simp only
  set d := min (10 * (Nat.log 2 t.length) ^ 2 / (α * (Nat.log 2 x.length + 1)) + 1)
    (D * (Nat.log 2 x.length + 1))
  set ℓ := Nat.log 2 t.length
  set a := α * (Nat.log 2 x.length + 1)
  obtain ⟨hg, hm⟩ := greedyDesign_eq d ℓ a
  rw [hg, List.take_take, ← List.map_take]
  apply List.map_congr_left
  intro z _
  rw [List.map_map]
  apply List.map_congr_left
  intro m hmem
  obtain ⟨k, rfl⟩ := hm m (List.mem_of_mem_take hmem)
  simp only [Function.comp_apply, blk_natBits]
  exact congrArg (fun l => t.getD (bitsToNat l) false) (sort_blockFromMask_map d k z)

end Cslib.Complexity.NisanWigderson.SeedList
