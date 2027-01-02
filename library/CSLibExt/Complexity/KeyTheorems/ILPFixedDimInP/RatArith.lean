/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Integer linear programming in fixed dimension: polynomial-time rational arithmetic
-/
module

public import CSLibExt.Complexity.KeyTheorems.ILPFixedDimInP.IntArith
public import CSLibExt.Computability.Complexity.PolynomialEncoding.RatEncArith
public import Mathlib.Data.Rat.Floor
import CSLibExt.Computability.Complexity.PolyTime.Combinators
import CSLibExt.Computability.Complexity.PolyTime.Fold
import CSLibExt.Computability.Complexity.PolyTimeKit.List

/-!
# Integer linear programming in fixed dimension: polynomial-time rational arithmetic

Rational numbers are encoded by triples `(s, p, q)` of a sign and two natural numbers, read as
`± p / q` by `Cslib.Complexity.Classes.toRat`, with the arithmetic of
`Cslib.Complexity.PolynomialEncoding.RatEncArith`. This module adds what the algorithm needs beyond
it: integers as encoded rationals (`ratOfInt`), quotients (`ratDiv`), the floor and the rounding to
the nearest integer, dot products in a fixed dimension (`ratDot`), the real matrix of a list of
rational rows (`Mmat`), and an element of a nonempty list with the least rational key (`argMin`).
The ring operations are collected in the ring code `ratCode`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP

open MetaMathlibExt.ComplexityTheory MetaMathlibExt.ComplexityTheory.PolyTime
open Cslib.Complexity.PolyTimeKit
open Cslib.Complexity.Classes (RatEnc toRat)
open Cslib.Complexity.PolynomialEncoding.RatEncArith

/-! ### Integers, quotients and the ring code -/

/-- **Integer as an encoded rational.** For a magnitude–sign pair $(m, s)$, the triple
$(\lnot s, m, 1)$, which encodes $m$ if $s$ is true and $-m$ if $s$ is false. -/
def ratOfInt (a : ℕ × Bool) : RatEnc := (!a.2, a.1, 1)

/-- **Value of an integer as an encoded rational.** For every magnitude–sign pair $a$, `ratOfInt a`
encodes the integer decoded from $a$. -/
theorem toRat_ratOfInt (a : ℕ × Bool) : toRat (ratOfInt a) = decodeIntILP a := by
  obtain ⟨m, s⟩ := a
  cases s <;> simp [toRat, ratOfInt, decodeIntILP]

/-- **Integers as encoded rationals are polynomial-time.** The map sending a magnitude–sign pair
$(m, s)$ to the triple $(\lnot s, m, 1)$ is polynomial-time computable. -/
theorem isPolyTime_ratOfInt : IsPolyTime ratOfInt := pair (snd.comp bnot) (pair fst (const 1))

/-- **Quotient of encoded rationals.** For triples $r$ and $(s, p, q)$, the product of $r$ and
$(s, q, p)$. -/
def ratDiv (r s : RatEnc) : RatEnc := ratEncMul r (s.1, s.2.2, s.2.1)

/-- **Value of a quotient.** For all encoded rationals $r$ and $s$, `ratDiv r s` encodes the
quotient of the numbers that $r$ and $s$ encode, which is $0$ when $s$ encodes $0$. -/
theorem toRat_ratDiv (r s : RatEnc) : toRat (ratDiv r s) = toRat r / toRat s := by
  have h : toRat (s.1, s.2.2, s.2.1) = (toRat s)⁻¹ := by
    obtain ⟨a, p, q⟩ := s
    cases a <;> simp [toRat, neg_div, inv_neg]
  rw [ratDiv, toRat_ratEncMul, h, div_eq_mul_inv]

/-- **Quotients of encoded rationals are polynomial-time.** The map sending a pair $(r, s)$ of
encoded rationals to `ratDiv r s` is polynomial-time computable. -/
theorem isPolyTime_ratDiv : IsPolyTime fun p : RatEnc × RatEnc => ratDiv p.1 p.2 :=
  comp2 fst (snd.comp (pair fst (pair (snd.comp snd) (snd.comp fst)))) isPolyTime_ratEncMul

/-- **Encoded rationals as a ring code of the rationals.** The triple $(s, p, q)$ is a code of the
rational number that it encodes, $-p/q$ if $s$ is true and $p/q$ if $s$ is false, read as $0$ when
$q = 0$. The chosen codes of $0$ and $1$ are $(\mathrm{false}, 0, 1)$ and $(\mathrm{false}, 1, 1)$,
and sums, products and negatives are those of encoded rationals. -/
def ratCode : RingCode RatEnc ℚ where
  val := toRat
  zero := (false, 0, 1)
  one := (false, 1, 1)
  add p := ratEncAdd p.1 p.2
  mul p := ratEncMul p.1 p.2
  neg := ratEncNeg
  val_zero := by simp [toRat]
  val_one := by simp [toRat]
  val_add p := toRat_ratEncAdd p.1 p.2
  val_mul p := toRat_ratEncMul p.1 p.2
  val_neg := toRat_ratEncNeg
  isPolyTime_add := isPolyTime_ratEncAdd
  isPolyTime_mul := isPolyTime_ratEncMul
  isPolyTime_neg := isPolyTime_ratEncNeg

/-- **Bound by the numerator.** For every triple $(s, p, q)$, the rational number that it encodes
has absolute value at most $p$. -/
theorem abs_toRat_le (r : RatEnc) : |toRat r| ≤ (r.2.1 : ℚ) := by
  obtain ⟨a, p, q⟩ := r
  have h : |toRat (a, p, q)| = (p : ℚ) / q := by cases a <;> simp [toRat, abs_div]
  rw [h]
  rcases Nat.eq_zero_or_pos q with rfl | hq
  · simp
  · exact div_le_self (Nat.cast_nonneg _) (by exact_mod_cast hq)

/-! ### Rounding -/

private theorem floor_toRat (r : RatEnc) :
    ⌊toRat r⌋ = (if r.1 then -(r.2.1 : ℤ) else (r.2.1 : ℤ)) / (r.2.2 : ℤ) := by
  obtain ⟨a, p, q⟩ := r
  rw [← Rat.floor_intCast_div_natCast]
  cases a <;> simp [toRat]

/-- **The floor of an encoded rational is polynomial-time.** The map sending a triple to the
greatest integer that is at most the rational number that it encodes is polynomial-time
computable. -/
theorem isPolyTime_floor_toRat : IsPolyTime fun r : RatEnc => ⌊toRat r⌋ :=
  have hp : IsPolyTime fun r : RatEnc => ((r.2.1 : ℕ) : ℤ) := polyCastInt (snd.comp fst)
  of_eq (polyEdivInt (polyIf fst (polyNegInt hp) hp) (polyCastInt (snd.comp snd))) fun r =>
    (floor_toRat r).symm

/-- **Rounding an encoded rational is polynomial-time.** The map sending a triple to the integer
nearest to the rational number that it encodes, halves being rounded up, is polynomial-time
computable. -/
theorem isPolyTime_round_toRat : IsPolyTime fun r : RatEnc => round (toRat r) :=
  of_eq ((comp2 polyId (const (false, 1, 2)) isPolyTime_ratEncAdd).comp isPolyTime_floor_toRat)
    fun r => by
      simp only [Function.comp_apply, toRat_ratEncAdd, round_eq]
      simp [toRat]

/-! ### Minimizers over a list -/

section ArgMin

variable {ε α : Type} [MetaMathlibExt.BitstringEncoding ε] [MetaMathlibExt.BitstringEncoding α]

-- The second of two pairs, or the first if its key is smaller.
private def minStep (q : (α × RatEnc) × (α × RatEnc)) : α × RatEnc :=
  if ratEncLe q.2.2 q.1.2 then q.2 else q.1

-- The first pair of least key among `p₀` and the pairs of a list.
private def minKey (l : List (α × RatEnc)) (p₀ : α × RatEnc) : α × RatEnc :=
  l.foldl (fun b p => minStep (p, b)) p₀

omit [MetaMathlibExt.BitstringEncoding α] in
private theorem minKey_spec : ∀ (l : List (α × RatEnc)) (p₀ : α × RatEnc),
    minKey l p₀ ∈ p₀ :: l ∧ ∀ p ∈ p₀ :: l, toRat (minKey l p₀).2 ≤ toRat p.2
  | [], p₀ => by simp [minKey]
  | q :: l, p₀ => by
    set b := minStep (q, p₀) with hb
    have hstep : minKey (q :: l) p₀ = minKey l b := rfl
    have hcases : (b = p₀ ∧ toRat p₀.2 ≤ toRat q.2) ∨ (b = q ∧ toRat q.2 ≤ toRat p₀.2) := by
      by_cases h : ratEncLe p₀.2 q.2 = true
      · left
        exact ⟨by simp [hb, minStep, h], (ratEncLe_iff p₀.2 q.2).mp h⟩
      · right
        exact ⟨by simp [hb, minStep, h],
          le_of_not_ge fun h' => h ((ratEncLe_iff p₀.2 q.2).mpr h')⟩
    have hbmem : b = p₀ ∨ b = q := hcases.imp (fun h => h.1) fun h => h.1
    have hble : toRat b.2 ≤ toRat p₀.2 ∧ toRat b.2 ≤ toRat q.2 := by
      rcases hcases with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rw [h1]
        exact ⟨le_rfl, h2⟩
      · rw [h1]
        exact ⟨h2, le_rfl⟩
    obtain ⟨h1, h2⟩ := minKey_spec l b
    have h3 := h2 b List.mem_cons_self
    rw [hstep]
    refine ⟨?_, fun p hp => ?_⟩
    · rcases List.mem_cons.mp h1 with h | h
      · rw [h]
        rcases hbmem with h' | h' <;> simp [h']
      · simp [h]
    · rcases List.mem_cons.mp hp with rfl | hp
      · exact h3.trans hble.1
      · rcases List.mem_cons.mp hp with rfl | hp
        · exact h3.trans hble.2
        · exact h2 p (List.mem_cons_of_mem _ hp)

/-- **Element of a list with the least key.** Let list elements have a chosen default element. For a
map $f$ to encoded rationals and a pair $(e, \ell)$ of an environment and a list: if $\ell$ is
nonempty, an element $a$ of $\ell$ for which the number that $f(e, a)$ encodes is least, and
otherwise the default element. -/
@[no_expose] def argMin [Inhabited α] (f : ε × α → RatEnc) (q : ε × List α) : α :=
  (minKey (q.2.map fun a => (a, f (q.1, a)))
    ((q.2.map fun a => (a, f (q.1, a))).headD default)).1

omit [MetaMathlibExt.BitstringEncoding ε] [MetaMathlibExt.BitstringEncoding α] in
/-- **The element with the least key is a minimizer.** For a map $f$ to encoded rationals, an
environment $e$ and a nonempty list $\ell$, the element $a_0$ = `argMin f (e, ℓ)` belongs to $\ell$,
and the number that $f(e, a_0)$ encodes is at most the number that $f(e, a)$ encodes for every
element $a$ of $\ell$. -/
theorem argMin_spec [Inhabited α] (f : ε × α → RatEnc) (e : ε) {l : List α} (hl : l ≠ []) :
    argMin f (e, l) ∈ l ∧ ∀ a ∈ l, toRat (f (e, argMin f (e, l))) ≤ toRat (f (e, a)) := by
  obtain ⟨a₀, l', rfl⟩ := List.exists_cons_of_ne_nil hl
  obtain ⟨h1, h2⟩ := minKey_spec ((a₀ :: l').map fun a => (a, f (e, a))) (a₀, f (e, a₀))
  have hmem : minKey ((a₀ :: l').map fun a => (a, f (e, a))) (a₀, f (e, a₀)) ∈
      (a₀ :: l').map fun a => (a, f (e, a)) := by
    rcases List.mem_cons.mp h1 with h | h
    · rw [h]
      exact List.mem_cons_self
    · exact h
  obtain ⟨a, ha, he⟩ := List.mem_map.mp hmem
  have harg : argMin f (e, a₀ :: l') = a := (congrArg Prod.fst he).symm
  rw [harg]
  refine ⟨ha, fun b hb => ?_⟩
  have h := h2 (b, f (e, b)) (List.mem_cons_of_mem _ (List.mem_map.mpr ⟨b, hb, rfl⟩))
  rw [← he] at h
  exact h

/-- **Finding an element with the least key is polynomial-time.** Let environments and list elements
form polynomial-time decodable types, and let list elements have a chosen default element. If a map
$f$ from pairs of an environment and an element to encoded rationals is polynomial-time computable,
then so is `argMin f`, which sends a pair $(e, \ell)$ of an environment and a list to an element $a$
of $\ell$ for which the number that $f(e, a)$ encodes is least when $\ell$ is nonempty, and to the
default element when $\ell$ is empty. -/
theorem isPolyTime_argMin [Inhabited α] [Decodable ε] [Decodable α] {f : ε × α → RatEnc}
    (hf : IsPolyTime f) : IsPolyTime (argMin f) := by
  have hstep : IsPolyTime (minStep (α := α)) :=
    ite (comp2 (snd.comp snd) (fst.comp snd) isPolyTime_ratEncLe) snd fst
  have hmin : IsPolyTime fun q : List (α × RatEnc) × (α × RatEnc) => minKey q.1 q.2 :=
    foldl (σ := α × RatEnc) minStep hstep 0 fun a s => by
      simp only [minStep]
      split_ifs <;> omega
  have hkeys : IsPolyTime (fun q : ε × List α => q.2.map fun a => (a, f (q.1, a))) :=
    polyListMap (g := fun p : ε × α => (p.2, f p)) fst snd (pair snd hf)
  exact (comp2 hkeys (hkeys.comp (headD default)) hmin).comp fst

end ArgMin

/-! ### Vectors and matrices -/

/-- **Entry of a rational vector.** For a list $w$ of encoded rationals and a natural number $i$,
the $i$-th element of $w$, counted from $0$, and the encoding $(\mathrm{false}, 0, 1)$ of $0$ when
$w$ has at most $i$ elements. -/
def qg (w : List RatEnc) (i : ℕ) : RatEnc := w.getD i (false, 0, 1)

/-- **Reading an entry of a rational vector is polynomial-time.** For a fixed natural number $i$,
the map sending a list $w$ of encoded rationals to `qg w i` is polynomial-time computable. -/
theorem isPolyTime_qg (i : ℕ) : IsPolyTime (fun w : List RatEnc => qg w i) :=
  polyListGetD polyId (const i) (const _)

/-- **Entries of a tabulated rational vector.** For natural numbers $i < N$ and a function $F$ from
the natural numbers to encoded rationals, entry $i$ of the list $(F(0), \dots, F(N-1))$ is
$F(i)$. -/
theorem qg_range_map {N i : ℕ} (hi : i < N) (F : ℕ → RatEnc) :
    qg ((List.range N).map F) i = F i := by
  simp [qg, List.getElem?_range hi]

/-- **Vector of a list of rational vectors.** For a list of lists of encoded rationals and a natural
number $i$, the $i$-th list, counted from $0$, and the empty list when there are at most $i$. -/
def qgv (ws : List (List RatEnc)) (i : ℕ) : List RatEnc := ws.getD i []

/-- **Reading a vector of a list of rational vectors is polynomial-time.** For a fixed natural
number $i$, the map sending a list `ws` of lists of encoded rationals to `qgv ws i` is
polynomial-time computable. -/
theorem isPolyTime_qgv (i : ℕ) : IsPolyTime (fun ws : List (List RatEnc) => qgv ws i) :=
  polyListGetD polyId (const i) (const [])

/-- **Members of a tabulated list of lists.** For natural numbers $i < N$ and a function $F$ from
the natural numbers to lists, member $i$ of the list $(F(0), \dots, F(N-1))$ of lists, read as the
empty list past the end, is $F(i)$. -/
theorem qgv_range_map {α : Type} {N i : ℕ} (hi : i < N) (F : ℕ → List α) :
    ((List.range N).map F).getD i [] = F i := by
  simp [List.getElem?_range hi]

/-- **Real matrix of rational rows.** For a natural number $n$ and a list $M$ of lists of encoded
rationals, the real $n \times n$ matrix whose entry $(i, j)$ is the number that the $j$-th element
of the $i$-th list of $M$ encodes, both counted from $0$, and $0$ where there is no such element. -/
noncomputable def Mmat (n : ℕ) (M : List (List RatEnc)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j => (toRat (qg (qgv M i) j) : ℝ)

/-- **Determinant of a rational matrix as a real matrix.** For a natural number $n$ and a list $M$
of lists of encoded rationals, the determinant of the real $n \times n$ matrix `Mmat n M` is the
number that `ratCode.det n M` encodes. -/
theorem det_Mmat (n : ℕ) (M : List (List RatEnc)) :
    (Mmat n M).det = (toRat (ratCode.det n M) : ℝ) :=
  (Rat.cast_det (ratCode.mat n M)).symm.trans (congrArg _ (ratCode.val_det M).symm)

/-- **Entries of an integer vector as rationals.** For a list $a$ of magnitude–sign pairs and a
natural number $i$, entry $i$ of the list of the encoded rationals of its members encodes entry $i$
of $a$; both are $0$ past the end. -/
theorem toRat_qg_map_ratOfInt (a : List (ℕ × Bool)) (i : ℕ) :
    toRat (qg (a.map ratOfInt) i) = rowEnt a i := by
  rw [qg, show ((false, 0, 1) : RatEnc) = ratOfInt (0, true) from rfl, List.getD_map,
    toRat_ratOfInt]
  rfl

/-- **Dot product of rational vectors.** For a natural number $m$ and two lists $v, w$ of encoded
rationals, an encoding of $\sum_{i < m} v_i w_i$, where missing entries count as $0$. -/
def ratDot (m : ℕ) : List RatEnc × List RatEnc → RatEnc := ratCode.dot m

/-- **Value of the rational dot product.** For a natural number $m$ and two lists $v, w$ of encoded
rationals, `ratDot m (v, w)` encodes $\sum_{i < m} v_i w_i$, where $v_i$ and $w_i$ are the numbers
that the entries $i$ encode, and $0$ past the end of a list. -/
theorem toRat_ratDot (m : ℕ) (p : List RatEnc × List RatEnc) :
    toRat (ratDot m p) = ∑ i ∈ Finset.range m, toRat (qg p.1 i) * toRat (qg p.2 i) :=
  ratCode.val_dot m p

/-- **Rational dot products of fixed length are polynomial-time.** For a fixed natural number $m$,
the map `ratDot m` is polynomial-time computable. It sends two lists of encoded rationals to an
encoding of the dot product of their first $m$ entries, where missing entries count as $0$. -/
theorem isPolyTime_ratDot (m : ℕ) : IsPolyTime (ratDot m) := ratCode.isPolyTime_dot m

end MetaMathlibExt.Complexity.KeyTheorems.ILPFixedDimInP
