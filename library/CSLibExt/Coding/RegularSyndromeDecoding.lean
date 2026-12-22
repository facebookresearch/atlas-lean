/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod

@[expose] public section

/-!
# Regular words and regular syndrome decoding

A binary word with $w$ chunks of size $m$ is regular when each chunk contains exactly one $1$.
Its Hamming weight is $w$, and regular words correspond bijectively to choices of one position
per chunk. For a binary parity-check matrix with these columns and any row index type, the
solutions for a given syndrome are the regular words with that syndrome. At syndrome zero these
are the regular words in the parity-check code. Both chunk parameters are natural numbers:
with no chunks the empty word is regular, and with a positive number of empty chunks no word
is regular. We formalize the solution set, not an instance distribution or a hardness claim.

## References

* Daniel Augot, Matthieu Finiasz, and Nicolas Sendrier,
  *A Family of Fast Syndrome Based Cryptographic Hash Functions*, Mycrypt 2005, LNCS 3715,
  pp. 64–83, Definition 1 (§2.2, p. 66) and §3.1, “Regular Syndrome Decoding (RSD)” (p. 67).
  https://doi.org/10.1007/11554868_6
* Eliana Carozza, Geoffroy Couteau, and Antoine Joux,
  *Short Signatures from Regular Syndrome Decoding in the Head*, EUROCRYPT 2023, Part V,
  LNCS 14008, pp. 532–563, Definition 2 and the regular example following it in §2.1.
  https://doi.org/10.1007/978-3-031-30589-4_19
-/

namespace Cslib.CodingTheory

open Matrix

variable {w m : ℕ} {ρ : Type*}

/-- **Regular binary word.** For natural $w$ and $m$, a binary word indexed by pairs of a chunk
and a position in that chunk has length $wm$. It is regular if each of the $w$ chunks has exactly
one nonzero coordinate among its $m$ positions. For $w=0$ the condition is vacuous; for $w>0$ and
$m=0$ it is impossible. See Augot, Finiasz, and Sendrier (Mycrypt 2005), Definition 1, and the
regular example following Definition 2 of Carozza, Couteau, and Joux (EUROCRYPT 2023), §2.1. -/
def IsRegularWord (x : Fin w × Fin m → ZMod 2) : Prop :=
  ∀ j : Fin w, ∃! i : Fin m, x (j, i) ≠ 0

/-- **Chunk weights characterize regularity.** A binary word with $w$ chunks of size $m$ is
regular if and only if each chunk has Hamming weight one, for any natural $w$ and $m$. -/
theorem isRegularWord_iff_hammingNorm_chunks {x : Fin w × Fin m → ZMod 2} :
    IsRegularWord x ↔ ∀ j : Fin w, hammingNorm (fun i : Fin m ↦ x (j, i)) = 1 := by
  simp only [IsRegularWord, hammingNorm, Finset.card_eq_one_iff_existsUnique, Finset.mem_filter,
    Finset.mem_univ, true_and]

/-- **Hamming weight of a regular word.** A regular binary word with $w$ chunks of size $m$ has
Hamming weight $w$, including weight zero when there are no chunks. -/
theorem IsRegularWord.hammingNorm_eq {x : Fin w × Fin m → ZMod 2} (hx : IsRegularWord x) :
    hammingNorm x = w := by
  choose p hp huniq using hx
  let e : {c : Fin w × Fin m // x c ≠ 0} ≃ Fin w :=
    { toFun := fun c ↦ c.val.1
      invFun := fun j ↦ ⟨(j, p j), hp j⟩
      left_inv := fun ⟨⟨j, i⟩, hi⟩ ↦ Subtype.ext (congrArg (j, ·) (huniq j i hi).symm)
      right_inv := fun _ ↦ rfl }
  rw [hammingNorm, ← Fintype.card_subtype, Fintype.card_congr e, Fintype.card_fin]

/-- **Binary word from position choices.** For natural `w` and `m`, put a `1` at the
chosen position `p j` in each of the `w` chunks of size `m` and put zeros elsewhere. -/
def regularWordOfPositions (p : Fin w → Fin m) : Fin w × Fin m → ZMod 2 :=
  fun c ↦ if c.2 = p c.1 then 1 else 0

/-- **Entry of the word from position choices.** The entry at `c` is `1` precisely when its
position `c.2` is the choice for chunk `c.1`, and `0` otherwise. -/
@[simp] theorem regularWordOfPositions_apply (p : Fin w → Fin m) (c : Fin w × Fin m) :
    regularWordOfPositions p c = if c.2 = p c.1 then 1 else 0 := rfl

/-- **Position choices and regular words.** For any natural $w$ and $m$, the map that places a
$1$ at position $p(j)$ of chunk $j$ and $0$ elsewhere is a bijection from all choices
$p : \mathrm{Fin}(w) \to \mathrm{Fin}(m)$ onto the regular binary words with those chunk sizes. -/
theorem bijOn_regularWord_of_positions :
    Set.BijOn (regularWordOfPositions (w := w) (m := m)) Set.univ {x | IsRegularWord x} := by
  refine ⟨?_, ?_, ?_⟩
  · intro p _
    rw [Set.mem_ofPred_eq]
    intro j
    exact ⟨p j, by simp, fun i hi ↦ by simpa using hi⟩
  · intro p _ q _ hpq
    funext j
    simpa [eq_comm] using congrFun hpq (j, p j)
  · intro x hx
    have hreg : IsRegularWord x := hx
    choose p hp huniq using hreg
    refine ⟨p, Set.mem_univ p, ?_⟩
    funext ⟨j, i⟩
    by_cases hi : i = p j
    · have binary : ∀ a : ZMod 2, a ≠ 0 → a = 1 := by decide
      simpa [hi] using (binary (x (j, p j)) (hp j)).symm
    · have hz : x (j, i) = 0 := not_ne_iff.mp fun hn ↦ hi (huniq j i hn)
      simp [hi, hz]

/-- **Regular syndrome solution set.** For natural $w$ and $m$, a binary parity-check matrix $H$
with columns indexed by the $w$ chunks of $m$ positions each and rows indexed by any type $\rho$,
and a binary syndrome $y$ indexed by $\rho$, this is the set of regular words $x$ satisfying
$Hx=y$. There is no promise of a solution. With $w=0$ the empty word is a solution exactly for
$y=0$; with $w>0$ and $m=0$ the set is empty. This is the solution relation of Carozza, Couteau,
and Joux (EUROCRYPT 2023), §2.1, Definition 2 and its regular example, and of Augot, Finiasz,
and Sendrier (Mycrypt 2005), §3.1, “Regular Syndrome Decoding (RSD)”. -/
def regularSyndromeSolutions (H : Matrix ρ (Fin w × Fin m) (ZMod 2)) (y : ρ → ZMod 2) :
    Set (Fin w × Fin m → ZMod 2) :=
  {x | IsRegularWord x ∧ LinearCode.syndrome H x = y}

/-- **Membership in a regular syndrome solution set.** For a binary matrix $H$ whose columns
index $w$ chunks of size $m$ and whose rows are arbitrary, and a binary syndrome $y$ on the rows,
a word is a solution exactly when it is regular and its matrix-vector product with $H$ is $y$. -/
theorem mem_regularSyndromeSolutions_iff {H : Matrix ρ (Fin w × Fin m) (ZMod 2)}
    {y : ρ → ZMod 2} {x : Fin w × Fin m → ZMod 2} :
    x ∈ regularSyndromeSolutions H y ↔ IsRegularWord x ∧ H *ᵥ x = y :=
  Iff.rfl

/-- **Regular words in a parity-check code.** For a binary parity-check matrix $H$ with arbitrary
rows and columns indexed by $w$ chunks of size $m$, the regular words of syndrome zero are
exactly the regular words in the linear code with parity-check matrix $H$. -/
theorem regularSyndromeSolutions_zero (H : Matrix ρ (Fin w × Fin m) (ZMod 2)) :
    regularSyndromeSolutions H 0 = {x | IsRegularWord x ∧ x ∈ LinearCode.ofParityCheck H} := by
  ext x
  exact and_congr_right' LinearCode.mem_ofParityCheck.symm

end Cslib.CodingTheory
