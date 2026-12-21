/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Coding.LinearCode
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic

/-!
# Systematic binary Hamming encoding using column labels

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.4, Definition 2.4.1, p. 40; §2.7, Exercises 2.17(c), p. 47, and
2.26, p. 50. The book defines the Hamming check and asks for a generator and linear-time
message extraction. Here the systematic generator and coordinate extraction are verified
without a runtime model.
-/

@[expose] public section
namespace Cslib.CodingTheory.SystematicHamming

open Finset LinearCode Matrix Module

/-- **Hamming message positions.** For $r$ binary checks the message positions are indexed by
those nonzero $r$-bit columns which are not unit vectors. The missing unit columns will carry
the parity bits of a systematic encoding.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.4, Definition 2.4.1, p. 40, and §2.7, Exercise 2.17(c), p. 47.
The definition uses all nonzero check labels, and the exercise asks for a generator. Here
nonzero nonunit labels are chosen as message positions and unit labels as parity positions. -/
abbrev Data (r : ℕ) := {v : Fin r → ZMod 2 // v ≠ 0 ∧ ∀ i, v ≠ Pi.single i 1}

/-- **Reindexing the columns of the binary Hamming check.** With $r$ check bits, label a message
position by its own nonzero nonunit binary column, and label parity position $i$ by the unit
vector $e_i$. The two sorts of positions are kept disjoint.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.4, Definition 2.4.1, p. 40, and §2.7, Exercise 2.17(c), p. 47.
The book labels check columns by nonzero binary vectors. Here the columns are reordered into
the message labels followed by the individual unit vectors to implement the systematic
construction. -/
def label (r : ℕ) : Data r ⊕ Fin r → {v : Fin r → ZMod 2 // v ≠ 0}
  | .inl v => ⟨v, v.prop.1⟩
  | .inr i => ⟨Pi.single i 1, fun h ↦ (by decide : (1 : ZMod 2) ≠ 0) (by simpa using congrFun h i)⟩

/-- **Number of information bits and coverage of the label set.** With $r$ binary checks,
the message and parity labels together give exactly one occurrence of each nonzero $r$-bit
vector. There are $r$ parity positions and $\max\{2^r-1-r,0\}$ message positions.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.4, Definition 2.4.1, p. 40, and §2.7, Exercise 2.17(c), p. 47.
The definition gives the usual Hamming length and dimension for positive r. Here the individual
coordinate types are counted and proved to cover the nonzero labels exactly, including the
natural-subtraction boundary conventions. -/
theorem labels_spec (r : ℕ) : Function.Bijective (label r) ∧
    Fintype.card (Data r) + r + 1 = 2 ^ r := by
  have bij : Function.Bijective (label r) := by
    constructor
    · rintro (v | i) (w | j) h
      · apply congrArg Sum.inl
        exact Subtype.ext (congrArg (fun z : {v : Fin r → ZMod 2 // v ≠ 0} ↦ z.val) h)
      · exact ((v.prop.2 j) (congrArg (fun z : {v : Fin r → ZMod 2 // v ≠ 0} ↦ z.val) h)).elim
      · exact ((w.prop.2 i) (congrArg (fun z : {v : Fin r → ZMod 2 // v ≠ 0} ↦ z.val) h.symm)).elim
      · have he := congrFun (congrArg (fun z : {v : Fin r → ZMod 2 // v ≠ 0} ↦ z.val) h) i
        by_cases hij : i = j
        · simp [hij]
        · simp [label, Pi.single_eq_of_ne hij] at he
    · rintro ⟨v, hv⟩
      by_cases h : ∃ i, v = Pi.single i 1
      · obtain ⟨i,rfl⟩ := h; exact ⟨Sum.inr i,rfl⟩
      · exact ⟨Sum.inl ⟨v,hv,fun i h' ↦ h ⟨i,h'⟩⟩,rfl⟩
  refine ⟨bij, ?_⟩
  have h := Fintype.card_congr (Equiv.ofBijective (label r) bij)
  rw [Fintype.card_sum, Fintype.card_fin] at h
  have h₀ := Fintype.card_subtype_compl (fun x : Fin r → ZMod 2 ↦ x = 0)
  simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, Fintype.card_unique] at h₀
  rw [h]
  have ht : Fintype.card {v : Fin r → ZMod 2 // v ≠ 0} = 2 ^ r - 1 := by
    convert h₀ using 1
  rw [ht, Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))]

/-- **Systematic generator for the binary Hamming code.** For $r$ check bits use one generator
row for each nonzero nonunit column $v$. In the message block it has only the bit at $v$ set;
in the parity block its entries are the bits of $v$ in order.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.17(c), p. 47. The exercise asks for a Hamming
generator. Here its rows have an identity message block and a parity block recording the bits
of the nonunit column label. -/
def generator (r : ℕ) : Matrix (Data r) (Data r ⊕ Fin r) (ZMod 2) :=
  fromCols 1 (fun v i ↦ v.val i)

/-- **The generator spans exactly the Hamming check kernel.** For $r$ binary checks, take the
matrix whose columns are the nonzero $r$-bit labels, ordered with data before parity. Its
kernel equals the row space of the generator $[I\mid A]$ in which row $v$ of $A$ is the
nonzero nonunit vector $v$ itself.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding
Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.17(c), p. 47. The exercise requests a generator
derived from the checks. Here the row space of the displayed systematic matrix is proved
exactly equal to the reordered check kernel. -/
theorem generator_spec (r : ℕ) : ofGenerator (generator r) =
    ofParityCheck (fun i j ↦ (label r j).val i) := by
  let A : Matrix (Data r) (Fin r) (ZMod 2) := fun v i ↦ v.val i
  change ofGenerator (fromCols (1 : Matrix (Data r) (Data r) (ZMod 2)) A) = _
  rw [systematic_eq A]
  congr 1
  ext i (v | j)
  · exact CharTwo.neg_eq _
  · simp [fromCols, label, Matrix.one_apply, Pi.single_apply]

/-- **Encoding and extraction in systematic order.** Let $u$ assign a bit to each nonzero
nonunit $r$-bit vector. Encoding $u$ with the systematic Hamming generator copies $u_v$ to
position $v$, while parity position $i$ contains $\sum_v u_v v_i$ in the binary field.
For every word satisfying the Hamming checks in this order, copying its data bits gives the
unique message whose encoding is that word. No elimination is required for extraction.

Source: V. Guruswami, A. Rudra and M. Sudan,
[*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf),
version of August 26, 2025, §2.7, Exercise 2.17(c), p. 47 and Exercise 2.26, p. 50
(systematic coordinate extraction; no machine-time model). -/
theorem encode_extract (r : ℕ) (u : Data r → ZMod 2) :
    encode (generator r) u = Sum.elim u (fun i ↦ ∑ v, u v * v.val i) ∧
    ∀ c ∈ ofParityCheck (fun i j ↦ (label r j).val i), ∀ v,
      encode (generator r) v = c ↔ v = c ∘ Sum.inl := by
  have enc (v : Data r → ZMod 2) : encode (generator r) v =
      Sum.elim v (fun i ↦ ∑ w, v w * w.val i) := by
    let A : Matrix (Data r) (Fin r) (ZMod 2) := fun w i ↦ w.val i
    change v ᵥ* (fromCols (1 : Matrix (Data r) (Data r) (ZMod 2)) A) = _
    rw [vecMul_fromCols, vecMul_one]; rfl
  refine ⟨enc u, ?_⟩
  intro c hc v
  rw [← generator_spec] at hc
  obtain ⟨w,rfl⟩ := mem_ofGenerator.mp hc
  have get (w : Data r → ZMod 2) : encode (generator r) w ∘ Sum.inl = w := by rw [enc]; rfl
  rw [get]
  constructor
  · intro H; simpa only [get] using congrArg (fun x ↦ x ∘ Sum.inl) H
  · rintro rfl; rfl

end Cslib.CodingTheory.SystematicHamming
