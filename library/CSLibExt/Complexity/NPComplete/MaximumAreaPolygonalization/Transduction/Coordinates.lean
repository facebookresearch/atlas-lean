/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/


module

public import CSLibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Gaps
public import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# Signed coordinates in polynomial time

For an input with a bitstring encoding, track the positive and negative parts
of each integer separately. This gives the coordinates in the format used by
`instanceOf`, including the quotients in `rounded`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction

local notation "Raw" => Cslib.Complexity.PolynomialEncoding.PolyRaw

variable {α : Type} [BitstringEncoding α]

/-- Both components of `parts` of the output are raw polynomial-time functions. -/
def PolyInt (f : α → ℤ) : Prop :=
  Raw (fun a => (f a).toNat) ∧ Raw (fun a => (-(f a)).toNat)

namespace PolyInt

variable {f g : α → ℤ}

/-- A fixed integer has polynomial-time parts by `PolyRaw.const`. -/
theorem const (z : ℤ) : PolyInt (fun _ : α => z) := ⟨.const _, .const _⟩

/-- A raw polynomial-time natural number gives polynomial-time parts after casting,
with constant negative part by `PolyRaw.const`. -/
theorem cast {m : α → ℕ} (hm : Raw m) : PolyInt (fun a => (m a : ℤ)) :=
  ⟨hm, (.const (0 : ℕ) : Raw (fun _ : α => 0)).congr fun a => by dsimp; omega⟩

/-- Negation preserves polynomial-time parts. -/
theorem neg (hf : PolyInt f) : PolyInt (fun a => -f a) :=
  ⟨hf.2, hf.1.congr fun a => by rw [neg_neg]⟩

-- Apply `PolyRaw.natSub` in both orders to normalize a difference.
private theorem diff {p q : α → ℕ} (hp : Raw p) (hq : Raw q)
    (h : ∀ a, (p a : ℤ) - q a = f a) : PolyInt f :=
  ⟨(hp.natSub hq).congr fun a => by rw [← h]; omega,
   (hq.natSub hp).congr fun a => by rw [← h]; omega⟩

/-- Addition preserves polynomial-time parts. -/
theorem add (hf : PolyInt f) (hg : PolyInt g) : PolyInt (fun a => f a + g a) :=
  diff (hf.1.natAdd hg.1) (hf.2.natAdd hg.2) fun a => by omega

/-- Subtraction preserves polynomial-time parts. -/
theorem sub (hf : PolyInt f) (hg : PolyInt g) : PolyInt (fun a => f a - g a) := by
  simp only [sub_eq_add_neg]
  exact hf.add hg.neg

/-- Multiplication preserves polynomial-time parts by distributing the two
differences from `Int.toNat_sub_toNat_neg`. -/
theorem mul (hf : PolyInt f) (hg : PolyInt g) : PolyInt (fun a => f a * g a) := by
  refine diff ((hf.1.natMul hg.1).natAdd (hf.2.natMul hg.2))
    ((hf.1.natMul hg.2).natAdd (hf.2.natMul hg.1)) fun a => ?_
  push_cast
  conv_rhs =>
    lhs; rw [← Int.toNat_sub_toNat_neg (f a)]
  conv_rhs =>
    rhs; rw [← Int.toNat_sub_toNat_neg (g a)]
  ring

/-- A fixed natural power preserves polynomial-time parts. -/
theorem pow (hf : PolyInt f) (k : ℕ) : PolyInt (fun a => f a ^ k) := by
  induction k with
  | zero => simp only [pow_zero]; exact const 1
  | succ k ih => simp only [pow_succ]; exact ih.mul hf

/-- A raw polynomial-time decision selects between two integers with
polynomial-time parts by applying `PolyRaw.ite` to each part. -/
theorem branch {p : α → Prop} [DecidablePred p] (hp : Raw (fun a => decide (p a)))
    (hf : PolyInt f) (hg : PolyInt g) : PolyInt (fun a => if p a then f a else g a) :=
  ⟨(hp.ite hf.1 hg.1).congr fun a => by by_cases h : p a <;> simp [h],
   (hp.ite hf.2 hg.2).congr fun a => by by_cases h : p a <;> simp [h]⟩

/-- With polynomial-time parts, negativity is decidable in raw polynomial time
by `PolyRaw.natLt` on the negative part and zero. -/
theorem negative (hf : PolyInt f) : Raw (fun a => decide (f a < 0)) :=
  (((.const 0 : Raw (fun _ : α => (0 : ℕ))).pair hf.2).comp .natLt).congr fun a => by
    simp only [decide_eq_decide]
    omega

/-- With polynomial-time parts, equality to zero is decidable in raw polynomial time
by comparing the two parts with `PolyRaw.natEq`. -/
theorem zero (hf : PolyInt f) : Raw (fun a => decide (f a = 0)) :=
  ((hf.1.pair hf.2).comp .natEq).congr fun a => by
    simp only [decide_eq_decide]
    omega

/-- Absolute value preserves polynomial-time parts. -/
theorem abs (hf : PolyInt f) : PolyInt (fun a => |f a|) := by
  convert branch hf.negative hf.neg hf using 1
  funext a
  split
  · exact abs_of_neg ‹_›
  · exact abs_of_nonneg (by omega)

/-- The signed quotient `rounded` preserves polynomial-time parts in both
inputs, including at a zero divisor. -/
theorem round (hf : PolyInt f) (hg : PolyInt g) :
    PolyInt (fun a => rounded (f a) (g a)) := by
  have hn := (hf.pow 10).1
  have h := branch hg.negative (cast (hn.natDiv hg.2)).neg (cast (hn.natDiv hg.1))
  convert h using 1
  funext a
  have hpos : 0 ≤ f a ^ 10 := by positivity
  unfold rounded
  split <;> rename_i ha <;>
    rw [Int.natCast_ediv, Int.toNat_of_nonneg hpos, Int.toNat_of_nonneg (by omega)]

end PolyInt

/-- Both coordinates of a grid point have polynomial-time parts. -/
def PolyPoint (x : α → Z) : Prop :=
  PolyInt (fun a => (x a).1) ∧ PolyInt (fun a => (x a).2)

namespace PolyPoint

variable {x y : α → Z}

/-- A fixed grid point has polynomial-time coordinates by `PolyInt.const`,
which uses `PolyRaw.const` for each part. -/
theorem const (z : Z) : PolyPoint (fun _ : α => z) := ⟨.const _, .const _⟩

/-- Adding grid points preserves polynomial-time coordinates. -/
theorem add (hx : PolyPoint x) (hy : PolyPoint y) : PolyPoint (fun a => x a + y a) :=
  ⟨hx.1.add hy.1, hx.2.add hy.2⟩

/-- Subtracting grid points preserves polynomial-time coordinates. -/
theorem sub (hx : PolyPoint x) (hy : PolyPoint y) : PolyPoint (fun a => x a - y a) :=
  ⟨hx.1.sub hy.1, hx.2.sub hy.2⟩

/-- Scaling a polynomial-time point by an integer with polynomial-time
parts preserves polynomial-time coordinates. -/
theorem scaleBy {f : α → ℤ} (hx : PolyPoint x) (hf : PolyInt f) :
    PolyPoint (fun a => mul (f a) (x a)) := ⟨hf.mul hx.1, hf.mul hx.2⟩

/-- The determinant of two polynomial-time points has polynomial-time parts. -/
theorem determinant (hx : PolyPoint x) (hy : PolyPoint y) :
    PolyInt (fun a => det (x a) (y a)) :=
  (hx.1.mul hy.2).sub (hx.2.mul hy.1)

/-- The index of a polynomial-time point has polynomial-time parts for a
raw polynomial-time grid bound. -/
theorem indexTime {b : α → ℕ} (hx : PolyPoint x) (hb : Raw b) :
    PolyInt (fun a => index (b a) (x a)) :=
  (((PolyInt.const 2).mul (.cast hb)).mul hx.1).add hx.2

/-- The first perturbation preserves polynomial-time coordinates for a raw
polynomial-time grid bound. -/
theorem coarseTime {b : α → ℕ} (hx : PolyPoint x) (hb : Raw b) :
    PolyPoint (fun a => coarse (b a) (x a)) := by
  have hi := hx.indexTime hb
  exact (hx.scaleBy ((PolyInt.cast hb).pow 40)).add
    (y := fun a => moment (index (b a) (x a))) ⟨hi, hi.pow 2⟩

end PolyPoint

end MetaMathlibExt.Complexity.NPComplete.MaximumAreaPolygonalization.Layout.Transduction
