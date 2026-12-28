/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.Choose
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Sparse integer matrices for Smith certificates

Shared by the cubic cusp, primitive middle form, quartic mirror twist, Kloosterman orbit
and sheared Mahler lattice computations. Certificates compare lists, not just their actions:
a zero diagonal entry can be stored as a singleton or as an empty row. We keep both encodings
and use only their common action in the exactness proof.
-/

@[expose] public section

namespace SparseSmith.Internal

open Finset

variable {m n l : ℕ}

/- An integer column vector with `n` entries. -/
abbrev Vec (n : ℕ) :=
  Fin n → ℤ

/- A sparse integer row, listed as column indices paired with coefficients. -/
abbrev Row (n : ℕ) :=
  List (Fin n × ℤ)

/- An integer matrix with `m` sparse rows and `n` columns. -/
abbrev Lin (m n : ℕ) :=
  Fin m → Row n

/- Evaluate a row on a vector, summing contributions even at repeated indices. -/
def value (x : Vec n) : Row n → ℤ
  | [] => 0
  | (j, c) :: t => c * x j + value x t

/- Insert a term into an ordered row, combining equal indices and dropping cancellations. -/
def insert (j : Fin n) (v : ℤ) : Row n → Row n
  | [] => if v = 0 then [] else [(j, v)]
  | (k, c) :: t =>
    if j < k then if v = 0 then (k, c) :: t else (j, v) :: (k, c) :: t
    else
      if j = k then if v + c = 0 then t else (k, v + c) :: t else (k, c) :: insert j v t

/- Inserting `(j, v)` adds `v * x j` to the value of the row on `x`. -/
lemma valueInsert (x : Vec n) (j : Fin n) (v : ℤ) (t : Row n) :
    value x (insert j v t) = v * x j + value x t := by
  induction t with
  | nil => by_cases h : v = 0 <;> simp [insert, value, h]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; by_cases h : j < k
    · by_cases e : v = 0 <;> simp [insert, value, h, e]
    · by_cases e : j = k
      · subst k; by_cases d : v + c = 0
        · simp [insert, value, d]; linear_combination -(x j) * d
        · simp [insert, value, d]; ring
      · simp only [insert, h, ↓reduceIte, e, value, ih]; ring

/- Add two sparse rows by inserting the terms of the first into the second. -/
def add : Row n → Row n → Row n
  | [], t => t
  | (j, c) :: s, t => insert j c (add s t)

/- Evaluation on a fixed vector preserves row addition. -/
lemma valueAdd (x : Vec n) (s t : Row n) :
    value x (add s t) = value x s + value x t := by
  induction s with
  | nil => simp [add, value]
  | cons z s ih => obtain ⟨j, c⟩ := z; simp [add, valueInsert, value, ih, add_assoc]

/- Multiply the coefficients of a row by `v`, returning the empty row for `v = 0`. -/
def scale (v : ℤ) (s : Row n) : Row n :=
  if v = 0 then [] else s.map fun z => (z.1, v * z.2)

/- Scaling a row scales its value by the same integer. -/
lemma valueScale (x : Vec n) (v : ℤ) (s : Row n) :
    value x (scale v s) = v * value x s := by
  by_cases hv : v = 0
  · simp [hv, scale, value]
  · induction s with
    | nil => simp [scale, hv, value]
    | cons z s ih =>
      obtain ⟨j, c⟩ := z; unfold scale at *
      simp only [hv, ↓reduceIte] at ih
      simp only [hv, ↓reduceIte, List.map_cons, value, ih]; ring

/- Apply a sparse matrix to a column vector by evaluating its rows. -/
def act (A : Lin m n) (x : Vec n) : Vec m := fun j => value x (A j)

/- Form a linear combination of the rows of `B` with the given sparse coefficients. -/
def comb (B : Lin m n) : Row m → Row n
  | [] => []
  | (j, c) :: r => add (scale c (B j)) (comb B r)

/- Evaluating a combination of rows of `B` on `x` evaluates its coefficients on `B x`. -/
lemma valueComb (x : Vec n) (B : Lin m n) (r : Row m) :
    value x (comb B r) = value (act B x) r := by
  induction r with
  | nil => rfl
  | cons z r ih => obtain ⟨j, c⟩ := z; simp [value, comb, valueAdd, valueScale, ih, act]

/- Multiply sparse matrices by forming row combinations. -/
def prod (A : Lin m n) (B : Lin n l) : Lin m l := fun j => comb B (A j)

/- Add sparse matrices row by row. -/
def plus (A B : Lin m n) : Lin m n := fun j => add (A j) (B j)

/- Scale every row of a sparse matrix by `t`. -/
def times (t : ℤ) (A : Lin m n) : Lin m n := fun j => scale t (A j)

/- The identity matrix with one term per row. -/
def ident (n : ℕ) : Lin n n := fun j => [(j, 1)]

/- The product acts by applying the right factor first, then the left. -/
lemma actProd (A : Lin m n) (B : Lin n l) (x : Vec l) :
    act (prod A B) x = act A (act B x) :=
  funext fun j => valueComb x B (A j)

/- The action of a sum is the sum of the actions. -/
lemma actPlus (A B : Lin m n) (x : Vec n) :
    act (plus A B) x = act A x + act B x :=
  funext fun j => valueAdd x (A j) (B j)

/- Scaling a matrix scales its action by the same integer. -/
lemma actTimes (t : ℤ) (A : Lin m n) (x : Vec n) :
    act (times t A) x = t • act A x :=
  funext fun j => by rw [act, times, valueScale]; rfl

/- The identity matrix fixes every vector. -/
lemma actId (x : Vec n) : act (ident n) x = x := by
  funext j
  simp [act, ident, value]

/- A sparse matrix acts additively on vectors. -/
lemma calcAdd (A : Lin m n) (x y : Vec n) : act A (x + y) = act A x + act A y := by
  funext j; change value (x + y) _ = value x _ + value y _
  induction A j with
  | nil => simp [value]
  | cons a l ih => obtain ⟨k, c⟩ := a; simp only [value, Pi.add_apply, ih]; ring

/- The action of a sparse matrix commutes with integer scaling of vectors. -/
lemma calcZ (A : Lin m n) (t : ℤ) (x : Vec n) : act A (t • x) = t • act A x := by
  funext j; change value (t • x) _ = t * value x _
  induction A j with
  | nil => simp [value]
  | cons z xs ih =>
    obtain ⟨k, c⟩ := z; rw [value, value, ih]
    change c * (t * x k) + t * value x xs = _; ring

/- The action of a sparse matrix as an additive homomorphism. -/
def toHom (A : Lin m n) : Vec n →+ Vec m
    where
  toFun := act A
  map_zero' := by have eq := calcZ A 0 (0 : Vec n); simpa only [zero_smul] using eq
  map_add' := calcAdd A

/- Evaluation on the `c`th unit vector sums the coefficients at column `c`. -/
lemma valueKronecker (c : Fin n) (s : Row n) :
    value (fun j => if j = c then 1 else 0) s =
      s.foldr (fun z a => if z.1 = c then z.2 + a else a) 0 := by
  induction s with
  | nil => rfl
  | cons z s ih => obtain ⟨j, g⟩ := z; by_cases h : j = c <;> simp [value, h, ih]

/- Row evaluation is the sum of the values on unit vectors weighted by the coordinates. -/
lemma valueTotal (v : Vec n) (s : Row n) :
    value v s = ∑ j : Fin n, value (fun k => if k = j then 1 else 0) s * v j := by
  induction s with
  | nil => simp [value]
  | cons z t ih =>
    obtain ⟨k, c⟩ := z; simp only [value, add_mul, sum_add_distrib]
    rw [ih]; congr 1; simp [mul_ite, ite_mul]

/- The ordinary matrix of a sparse matrix, obtained by evaluating rows on unit vectors. -/
def mat (M : Lin m n) : Matrix (Fin m) (Fin n) ℤ := fun r c =>
  value (fun j => if j = c then 1 else 0) (M r)

/- Apply `V` and reduce each coordinate `j` modulo `ds j`, keeping integers at modulus zero. -/
def diagHom (V : Lin n n) (ds : Fin n → ℕ) : Vec n →+ (∀ j : Fin n, ZMod (ds j))
    where
  toFun x := fun j => (act V x j : ZMod (ds j))
  map_zero' := by
    funext j; have z := congrFun (toHom V).map_zero j
    change act V 0 j = 0 at z; change (act V 0 j : ZMod (ds j)) = 0; rw [z, Int.cast_zero]
  map_add' x
    y := by
    funext j; change (act V (x + y) j : ZMod (ds j)) = _
    rw [calcAdd, Pi.add_apply, Int.cast_add]; rfl

section

variable (diagonal : ∀ {n : ℕ}, (Fin n → ℕ) → Lin n n)

/- A certificate of the row-list identities `G = B (C H)`, `G S = B C`, two-sided inverses
for `V` and `W`, and `(V C) W = diagonal ds`. No divisibility order on `ds` is required. -/
def isSmithWith (a n : ℕ) (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ) : Prop :=
  G = prod B (prod C H) ∧
    prod G S = prod B C ∧
      prod V Vi = ident n ∧
        prod Vi V = ident n ∧
          prod W Wi = ident n ∧ prod Wi W = ident n ∧ prod (prod V C) W = diagonal ds

/- If the diagonal acts by coordinatewise multiplication and `B` acts injectively, the
certificate makes `diagHom V ds` surjective with kernel the preimage under `B` of the image
of `G`. -/
lemma smithExact {a n : ℕ}
    (actDiag : ∀ (d : Fin n → ℕ) (x : Vec n) (j : Fin n), act (diagonal d) x j = (d j : ℤ) * x j)
    (B : Lin n n) (G : Lin n a) (C : Lin n n) (H : Lin n a)
    (S : Lin a n) (V Vi W Wi : Lin n n) (ds : Fin n → ℕ)
    (inj : Function.Injective (act B)) (h : isSmithWith (@diagonal) a n B G C H S V Vi W Wi ds) :
    let f := diagHom V ds
    Function.Surjective f ∧ ∀ x : Vec n, f x = 0 ↔ ∃ z : Vec a, act G z = act B x := by
  obtain ⟨g1, g2, v1, v2, w1, _, d⟩ := h; dsimp only; constructor
  · intro y; let x : Vec n := fun j => ZMod.cast (y j); refine ⟨act Vi x, ?_⟩; funext j
    change (act V (act Vi x) j : ZMod (ds j)) = y j; rw [← actProd, v1, actId]
    exact ZMod.intCast_zmod_cast _
  · intro x; constructor
    · intro z
      have div (j : Fin n) : (ds j : ℤ) ∣ act V x j :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd ..).mp (congrFun z j)
      choose u hu using div
      have hu' : act V x = act (diagonal ds) u := by funext j; rw [actDiag, hu]
      rw [← d, actProd, actProd] at hu'; have eq := congrArg (act Vi) hu'
      rw [← actProd Vi V, ← actProd Vi V, v2, actId, actId] at eq
      exact ⟨act S (act W u), by rw [← actProd, g2, actProd, ← eq]⟩
    · rintro ⟨u, hu⟩; rw [g1, actProd, actProd] at hu; have eq := inj hu; rw [← eq]
      funext j; change (act V (act C (act H u)) j : ZMod (ds j)) = 0
      let y := act H u; have yy : y = act W (act Wi y) := by rw [← actProd, w1, actId]
      have e : act V (act C y) = act (diagonal ds) (act Wi y) := by
        rw [← d, actProd, actProd, ← yy]
      rw [show act V (act C (act H u)) = act (diagonal ds) (act Wi y) from e, actDiag,
        Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul]

end

namespace KeepZeros

/- Represent every diagonal entry by a singleton row, including zeros. -/
def diagonal (d : Fin n → ℕ) : Lin n n := fun j => [(j, (d j : ℤ))]

/- The singleton-row diagonal acts by coordinatewise multiplication. -/
lemma actDiag (d : Fin n → ℕ) (x : Vec n) (j : Fin n) :
    act (diagonal d) x j = (d j : ℤ) * x j := by simp [act, diagonal, value]

/- Smith certificate with singleton rows for all diagonal entries. -/
abbrev isSmith := isSmithWith (@diagonal)

end KeepZeros

namespace DropZeros

/- Represent nonzero diagonal entries by singleton rows and zeros by empty rows. -/
def diagonal (d : Fin n → ℕ) : Lin n n := fun j =>
  if d j = 0 then [] else [(j, (d j : ℤ))]

/- The diagonal with empty zero rows acts by coordinatewise multiplication. -/
lemma actDiag (d : Fin n → ℕ) (x : Vec n) (j : Fin n) :
    act (diagonal d) x j = (d j : ℤ) * x j := by
  by_cases h : d j = 0 <;> simp [act, diagonal, value, h]

/- Smith certificate with empty rows for zero diagonal entries. -/
abbrev isSmith := isSmithWith (@diagonal)

end DropZeros

/-! ## Counting entries for the quartic mirror and Kloosterman lattices -/

/- Count occurrences of indices in `Fin n` in an array of `n` bins. -/
def hist {n : ℕ} (t : List (Fin n)) : Array ℕ :=
  t.foldl (fun z k => z.modify k.val (· + 1)) (Array.replicate n 0)

/- Incrementing the bins of a size-`n` array along a list of indices increases the entry
at `k` by the number of occurrences of `k`. -/
lemma countFold {n : ℕ} (l : List (Fin n)) (z : Array ℕ) (hz : z.size = n)
    (k : Fin n) :
    (l.foldl (fun z a => z.modify a.val (· + 1)) z).getD k.val 0 =
      z.getD k.val 0 + l.count k := by
  induction l generalizing z with
  | nil => simp
  | cons a t ih =>
    rw [List.foldl_cons, ih _ (by simpa using hz)]; by_cases h : a = k
    · subst a; simp [Array.getD, hz, k.isLt, Array.getElem_modify]; omega
    · have ne : a.val ≠ k.val := fun e => h (Fin.ext e)
      simp [h, Array.getD, hz, k.isLt, Array.getElem_modify, ne]

end SparseSmith.Internal
