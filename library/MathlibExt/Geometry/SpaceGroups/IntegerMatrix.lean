/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Prod
import Mathlib.Data.List.Nodup
import Mathlib.Data.List.Perm.Subperm
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Integer vectors and matrices as tuples

Vectors of `ℤ³` as triples of integers (`IntVec`) and `3 × 3` integer matrices as triples of columns
(`IntMat`), with products, determinants and adjugates, a coding of small vectors and matrices by
natural numbers (`balancedVec`, `balancedMat`), and five lists of integer vectors, called frames
(`frames`). These are the data in which the tables of the space groups are written. Tuples are used
instead of `Matrix (Fin 3) (Fin 3) ℤ` because the tables are checked by kernel reduction; `toLin`
gives the linear map of such a matrix.

The module also contains a counting lemma for lists, `exists_mem_of_length_le`.
-/

@[expose] public section

namespace MathlibExt.Geometry.SpaceGroups

/-- An integer vector with three coordinates, as a triple. -/
abbrev IntVec := ℤ × ℤ × ℤ

/-- A $3 \times 3$ integer matrix, as the triple of its columns. The matrix product is `mulMat`; the
operation `*` of this type is entrywise. -/
abbrev IntMat := IntVec × IntVec × IntVec

/-- The component of a triple at place `0`, `1` or, for every larger index, `2`. -/
def triple {α : Type} (t : α × α × α) (s : ℕ) : α :=
  if s = 0 then t.1 else if s = 1 then t.2.1 else t.2.2

/-- The product $m x$ of an integer matrix $m$ and an integer vector $x$. -/
def mulVec (m : IntMat) (x : IntVec) : IntVec :=
  (m.1.1 * x.1 + m.2.1.1 * x.2.1 + m.2.2.1 * x.2.2,
    m.1.2.1 * x.1 + m.2.1.2.1 * x.2.1 + m.2.2.2.1 * x.2.2,
    m.1.2.2 * x.1 + m.2.1.2.2 * x.2.1 + m.2.2.2.2 * x.2.2)

/-- The product $a b$ of two integer matrices. -/
def mulMat (a b : IntMat) : IntMat := (mulVec a b.1, mulVec a b.2.1, mulVec a b.2.2)

/-- The identity matrix. -/
def oneMat : IntMat := ((1, 0, 0), (0, 1, 0), (0, 0, 1))

/-- The determinant of the matrix with columns $x$, $y$ and $z$. -/
def detVec (x y z : IntVec) : ℤ :=
  x.1 * y.2.1 * z.2.2 - x.1 * z.2.1 * y.2.2 - y.1 * x.2.1 * z.2.2 + y.1 * z.2.1 * x.2.2 +
    z.1 * x.2.1 * y.2.2 - z.1 * y.2.1 * x.2.2

/-- The determinant of an integer matrix. -/
def detMat (m : IntMat) : ℤ := detVec m.1 m.2.1 m.2.2

/-- The scalar product $a \cdot b$ of two integer vectors. -/
def dotVec (a b : IntVec) : ℤ := a.1 * b.1 + a.2.1 * b.2.1 + a.2.2 * b.2.2

/-- The integer $f_0 \cdot y_0 + f_1 \cdot y_1 + f_2 \cdot y_2$, where $f_0$, $f_1$, $f_2$ are the
columns of the integer matrix $f$ and $y$ is a sequence of integer vectors. -/
def intForm (f : IntMat) (y : ℕ → IntVec) : ℤ :=
  dotVec f.1 (y 0) + dotVec f.2.1 (y 1) + dotVec f.2.2 (y 2)

/-- Let $r$ be the remainder of $n$ modulo $b$. This is the integer $r$ if $2 r < b$, and $r - b$
otherwise. -/
def balancedDigit (b n : ℕ) : ℤ :=
  if 2 * (n % b) < b then Int.ofNat (n % b) else Int.subNatNat (n % b) b

/-- The integer vector whose coordinates are the values of `balancedDigit b` at $c$, $\lfloor c / b
\rfloor$ and $\lfloor c / b^2 \rfloor$. -/
def balancedVec (b c : ℕ) : IntVec :=
  (balancedDigit b c, balancedDigit b (c / b), balancedDigit b (c / b ^ 2))

/-- The integer matrix whose columns are the values of `balancedVec b` at $c$, $\lfloor c / b^3
\rfloor$ and $\lfloor c / b^6 \rfloor$: its nine entries, column after column, are the values of
`balancedDigit b` at $\lfloor c / b^j \rfloor$ for $j = 0, \dots, 8$. -/
def balancedMat (b c : ℕ) : IntMat :=
  (balancedVec b c, balancedVec b (c / b ^ 3), balancedVec b (c / b ^ 6))

/-- $a (b x) = (a b) x$ for integer matrices $a$, $b$ and an integer vector $x$. -/
theorem mulVec_mulVec (a b : IntMat) (x : IntVec) :
    mulVec a (mulVec b x) = mulVec (mulMat a b) x := by
  ext <;> simp only [mulMat, mulVec] <;> ring

/-- $(a b) c = a (b c)$ for integer matrices. -/
theorem mulMat_assoc (a b c : IntMat) : mulMat (mulMat a b) c = mulMat a (mulMat b c) := by
  simp only [mulMat, mulVec_mulVec]

/-- The identity matrix times $a$ is $a$. -/
theorem oneMat_mulMat (a : IntMat) : mulMat oneMat a = a := by
  ext <;> simp [mulMat, mulVec, oneMat]

/-- $a$ times the identity matrix is $a$. -/
theorem mulMat_oneMat (a : IntMat) : mulMat a oneMat = a := by
  ext <;> simp [mulMat, mulVec, oneMat]

/-- The adjugate of an integer matrix. -/
def adjMat (m : IntMat) : IntMat :=
  ((m.2.1.2.1 * m.2.2.2.2 - m.2.2.2.1 * m.2.1.2.2, m.2.2.2.1 * m.1.2.2 - m.1.2.1 * m.2.2.2.2,
      m.1.2.1 * m.2.1.2.2 - m.2.1.2.1 * m.1.2.2),
    (m.2.2.1 * m.2.1.2.2 - m.2.1.1 * m.2.2.2.2, m.1.1 * m.2.2.2.2 - m.2.2.1 * m.1.2.2,
      m.2.1.1 * m.1.2.2 - m.1.1 * m.2.1.2.2),
    (m.2.1.1 * m.2.2.2.1 - m.2.2.1 * m.2.1.2.1, m.2.2.1 * m.1.2.1 - m.1.1 * m.2.2.2.1,
      m.1.1 * m.2.1.2.1 - m.2.1.1 * m.1.2.1))

/-- $m (\operatorname{adj}(m) x) = \det(m) x$ for an integer matrix $m$ and an integer vector $x$.
-/
theorem mulVec_adjMat (m : IntMat) (x : IntVec) :
    mulVec m (mulVec (adjMat m) x) = detMat m • x := by
  ext <;> simp [mulVec, adjMat, detMat, detVec] <;> ring

/-- $\det(a b) = \det(a) \det(b)$ for integer matrices. -/
theorem detMat_mulMat (a b : IntMat) : detMat (mulMat a b) = detMat a * detMat b := by
  simp only [detMat, detVec, mulMat, mulVec]
  ring

/-- If $\det(m) = 1$, then $m \operatorname{adj}(m)$ is the identity matrix. -/
theorem mulMat_adjMat {m : IntMat} (h : detMat m = 1) : mulMat m (adjMat m) = oneMat := by
  simp only [detMat, detVec] at h
  ext <;> simp only [mulMat, mulVec, adjMat, oneMat] <;> first | ring1 | linear_combination h

/-- If $\det(m) = 1$, then $\operatorname{adj}(m) m$ is the identity matrix. -/
theorem adjMat_mulMat {m : IntMat} (h : detMat m = 1) : mulMat (adjMat m) m = oneMat := by
  simp only [detMat, detVec] at h
  ext <;> simp only [mulMat, mulVec, adjMat, oneMat] <;> first | ring1 | linear_combination h

/-- If $\det(m) = 1$ and $m a = m b$, then $a = b$. -/
theorem mulMat_left_cancel {m a b : IntMat} (hm : detMat m = 1) (h : mulMat m a = mulMat m b) :
    a = b := by
  rw [← oneMat_mulMat a, ← adjMat_mulMat hm, mulMat_assoc, h, ← mulMat_assoc, adjMat_mulMat hm,
    oneMat_mulMat]

/-- If $\det(m) = 1$ and $a m = b m$, then $a = b$. -/
theorem mulMat_right_cancel {m a b : IntMat} (hm : detMat m = 1) (h : mulMat a m = mulMat b m) :
    a = b := by
  rw [← mulMat_oneMat a, ← mulMat_adjMat hm, ← mulMat_assoc, h, mulMat_assoc, mulMat_adjMat hm,
    mulMat_oneMat]

/-- Let $L$ be a list without repetitions, $L'$ a list that is not longer than $L$, and $R$ a
relation such that every $a \in L$ is related to some $b \in L'$ and no two distinct members of $L$
are related to the same element. Then every $b \in L'$ is related to some $a \in L$. -/
theorem exists_mem_of_length_le {α : Type*} {L L' : List α} (hL : L.Nodup)
    (hlen : L'.length ≤ L.length) {R : α → α → Prop} (hex : ∀ a ∈ L, ∃ b ∈ L', R a b)
    (hinj : ∀ a ∈ L, ∀ a' ∈ L, ∀ b, R a b → R a' b → a = a') : ∀ b ∈ L', ∃ a ∈ L, R a b := by
  intro b hb
  have : Nonempty α := ⟨b⟩
  choose! f hf using hex
  have hnd : (L.map f).Nodup :=
    hL.map_on fun a ha a' ha' he ↦ hinj a ha a' ha' (f a) (hf a ha).2 (he ▸ (hf a' ha').2)
  have hsub : L.map f ⊆ L' := by
    intro c hc
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hc
    exact (hf a ha).1
  have hperm := (hnd.subperm hsub).perm_of_length_le (by rwa [List.length_map])
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp (hperm.mem_iff.mpr hb)
  exact ⟨a, ha, (hf a ha).2⟩

/-- The five lists of integer vectors that consist of the standard basis and, before it, of no
vector; of $(1, -1, 0)$; of $(1, -1, -1)$; of $(1, -1, 0)$ and $(0, 1, -1)$; and of $(1, -1, 0)$,
$(1, 0, -1)$ and $(1, -1, -1)$. -/
def frames : List (List IntVec) :=
  let b := [(1, 0, 0), (0, 1, 0), (0, 0, 1)]
  [b, (1, -1, 0) :: b, (1, -1, -1) :: b, (1, -1, 0) :: (0, 1, -1) :: b,
    (1, -1, 0) :: (1, 0, -1) :: (1, -1, -1) :: b]

/-- The vectors of a list, followed by their opposites. -/
def signedVecs (r : List IntVec) : List IntVec := r ++ r.map fun v ↦ (-v.1, -v.2.1, -v.2.2)

end MathlibExt.Geometry.SpaceGroups
