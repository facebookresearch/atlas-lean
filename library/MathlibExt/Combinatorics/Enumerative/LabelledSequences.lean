/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.PowerSeries.ExponentialGeneratingFunction
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Finset.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Basic

/-! # Labelled products and fixed-length sequences -/

@[expose] public section

namespace MathlibExt

universe u v

/-- A labelled class has a finite type of objects in each size. A size-`n` object carries
its standard `Fin n` labelling (zero-based ranks for the book's `1,…,n`), not an orbit of
structures under permutation. Its size-zero type need not be empty or a singleton.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
Cambridge University Press, 2009, Definitions I.1 and II.1, pp. 16 and 96. -/
structure LabelledClass where
  obj : ℕ → Type u
  fintypeObj : ∀ n, Fintype (obj n)

attribute [instance] LabelledClass.fintypeObj

namespace LabelledClass

/-- Increasing expansion sends the standard ranks to their labels in `s`. Its inverse
is order-preserving reduction. The same bijection applies to the empty label set.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, pp. 100–101, reduction and expansion. -/
def labelRanks {α : Type*} [LinearOrder α] (s : Finset α) : Fin s.card ≃o s :=
  s.orderIsoOfFin rfl

/-- The number of well-labelled objects of size `n` is the cardinality of the `n`th layer.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, Definition I.2 and §II.1, p. 97. -/
def count (A : LabelledClass.{u}) (n : ℕ) : ℕ := Fintype.card (A.obj n)

/-- The exponential generating function over `ℚ` has coefficient `count A n / n!`.
This is a formal series; no convergence of a function of a real or complex argument is assumed.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, Definition II.2 and Eq. (1), pp. 97–98, and Appendix A.5, pp. 730–731. -/
def egf (A : LabelledClass.{u}) : PowerSeries ℚ :=
  PowerSeries.mk (fun n => (A.count n : ℚ) / n.factorial)

/-- Multiplying a coefficient of the EGF by `n!` recovers the count in `ℚ`.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, Definition II.2 and Eq. (1), pp. 97–98. -/
theorem factorial_mul_coeff_egf (A : LabelledClass.{u}) (n : ℕ) :
    (n.factorial : ℚ) * PowerSeries.coeff n A.egf = A.count n := by
  rw [egf, PowerSeries.coeff_mk, mul_comm, div_mul_cancel₀ _]
  exact_mod_cast Nat.factorial_ne_zero n

/-- The EGF's constant term counts the objects on the empty label set.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.1, p. 98, size-zero objects. -/
theorem constantCoeff_egf (A : LabelledClass.{u}) :
    PowerSeries.constantCoeff A.egf = A.count 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff_apply]
  simp [egf]

/-- The labelled product consists of ordered pairs. Choose `s ⊆ range n` for the first
component and give the second its complement. Store each component by its unique
order-preserving reduction: `labelRanks` on `s` and on `range n \ s` reconstructs their
weak labels without any further choices. The two parts are disjoint and some may be empty.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, Definition II.3 and Eqs. (4)–(6), p. 101. -/
def prod (A : LabelledClass.{u}) (B : LabelledClass.{v}) : LabelledClass.{max u v} where
  obj n := Σ s : ↥((Finset.range n).powerset),
    A.obj s.val.card × B.obj ((Finset.range n) \ s.val).card
  fintypeObj _ := inferInstance

/-- Count a labelled product by choosing an actual subset of labels, then a reduced object
on each side. The complement of a size-`i` subset of `range n` has size `n-i`.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, Eqs. (4)–(7), pp. 101–102.

Derived here by counting the fibers of the chosen label set. -/
theorem count_prod_subsets (A : LabelledClass.{u}) (B : LabelledClass.{v}) (n : ℕ) :
    (A.prod B).count n = ∑ s ∈ (Finset.range n).powerset,
      A.count s.card * B.count (n - s.card) := by
  unfold count
  change Fintype.card (Σ s : ↥((Finset.range n).powerset),
    A.obj s.val.card × B.obj ((Finset.range n) \ s.val).card) = _
  rw [Fintype.card_sigma]
  simp only [Fintype.card_prod, Finset.univ_eq_attach]
  calc
    _ = ∑ s ∈ (Finset.range n).powerset.attach,
        Fintype.card (A.obj s.val.card) * Fintype.card (B.obj (n - s.val.card)) := by
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [Finset.card_sdiff_of_subset (Finset.mem_powerset.mp s.property), Finset.card_range]
    _ = _ := Finset.sum_attach (Finset.range n).powerset
      (fun s => Fintype.card (A.obj s.card) * Fintype.card (B.obj (n - s.card)))

/-- Grouping first-component label sets by cardinality gives the binomial convolution.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, Eq. (7), p. 102. -/
theorem count_prod (A : LabelledClass.{u}) (B : LabelledClass.{v}) (n : ℕ) :
    (A.prod B).count n = ∑ i ∈ Finset.range (n + 1),
      n.choose i * A.count i * B.count (n - i) := by
  rw [count_prod_subsets, Finset.sum_powerset, Finset.card_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_powersetCard i (Finset.range n) (fun j => A.count j * B.count (n - j)),
    Finset.card_range, nsmul_eq_mul, Nat.cast_id, mul_assoc]

/-- The EGF of the ordered labelled product is the product of the EGFs.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, Eq. (7), p. 102, and Theorem II.1, pp. 103–104. -/
theorem egf_prod (A : LabelledClass.{u}) (B : LabelledClass.{v}) :
    (A.prod B).egf = A.egf * B.egf :=
  GraphTheory.TournamentScoreSequenceWanted.egf_mul A.count B.count (A.prod B).count
    (count_prod_subsets A B)

/-- The empty sequence is the neutral labelled class with one size-zero object and no others.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.1, p. 98, and §II.2.1, sequence construction on p. 102. -/
def emptySequence : LabelledClass.{u} where
  obj n := ULift (PLift (n = 0))
  fintypeObj _ := inferInstance

/-- An empty sequence contributes one size-zero object and nothing in positive sizes.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, sequence construction on p. 102. -/
theorem count_emptySequence (n : ℕ) : count (emptySequence.{u}) n = if n = 0 then 1 else 0 := by
  by_cases h : n = 0
  · subst n
    rfl
  · have : IsEmpty ((emptySequence.{u}).obj n) := ⟨fun x => h x.down.down⟩
    simp [count, h]

/-- The empty list has EGF `1`.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1 and Theorem II.1, pp. 102–104. -/
theorem egf_emptySequence : (emptySequence.{u}).egf = 1 := by
  ext n
  cases n <;> simp [egf, count_emptySequence, PowerSeries.coeff_one]

/-- A sequence of `k` labelled `A` objects is the `k`-fold ordered labelled product.
The first component receives a subset and the tail is reduced on the complement. Expanding
its labels in rank order gives all the remaining components their disjoint original label
sets. In length zero there is just the empty list, and a component in positive length can
itself have size zero.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, Note II.2 and the sequence construction, p. 102. -/
def fixedLength (A : LabelledClass.{u}) : ℕ → LabelledClass.{u}
  | 0 => emptySequence
  | k + 1 => A.prod (fixedLength A k)

/-- **Exponential generating function for labelled sequences of fixed length.** For every
`k`, the EGF for length `k` is the `k`th power. The empty list has EGF `1`; there is no
empty-size-zero-layer hypothesis for this fixed-length construction.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, p. 102, and Theorem II.1, fixed-length sequence rule on p. 104. -/
theorem egf_fixedLength (A : LabelledClass.{u}) (k : ℕ) : (A.fixedLength k).egf = A.egf ^ k := by
  induction k with
  | zero => simpa only [fixedLength, pow_zero] using egf_emptySequence.{u}
  | succ k ih => rw [fixedLength, egf_prod, ih, pow_succ']

/-- If size zero is empty, the length of each sequence is at most its total size.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, admissibility condition for unrestricted sequences, p. 102.

Derived here by counting the labels allocated to a nonempty head and to its tail. -/
theorem length_le_size (A : LabelledClass.{u}) (h : IsEmpty (A.obj 0))
    {k n : ℕ} (o : (A.fixedLength k).obj n) : k ≤ n := by
  induction k generalizing n with
  | zero => exact Nat.zero_le n
  | succ k ih =>
    rcases o with ⟨s, a, q⟩
    have hn : 0 < s.val.card := by
      by_contra hc
      have he : s.val.card = 0 := by omega
      exact h.false (he ▸ a)
    have hsub := Finset.mem_powerset.mp s.property
    have hle := Finset.card_le_card hsub
    rw [Finset.card_range] at hle
    have ht := ih q
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_range] at ht
    omega

/-- For a class with no size-zero objects, unrestricted labelled sequences are the disjoint
union of the fixed-length layers. The fiber is finite because every admissible length on
`n` labels is at most `n`. The restriction is not used by `fixedLength` or `egf_fixedLength`.

Source: P. Flajolet and R. Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf),
2009, §II.2.1, sequence construction and the size-zero condition, p. 102. -/
def sequences (A : LabelledClass.{u}) (h : IsEmpty (A.obj 0)) : LabelledClass.{u} where
  obj n := Σ k : ℕ, (A.fixedLength k).obj n
  fintypeObj n := Fintype.ofEquiv (Σ k : Fin (n + 1), (A.fixedLength k.val).obj n)
    { toFun := fun ⟨k, o⟩ => ⟨k.val, o⟩
      invFun := fun ⟨k, o⟩ => ⟨⟨k, Nat.lt_succ_of_le (A.length_le_size h o)⟩, o⟩
      left_inv := by rintro ⟨⟨k, hk⟩, o⟩; rfl
      right_inv := by rintro ⟨k, o⟩; rfl }

end LabelledClass
end MathlibExt
