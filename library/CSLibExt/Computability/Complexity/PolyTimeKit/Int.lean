/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolyTimeKit.NatArith
public import MathlibExt.Computability.SemialgebraicInstance
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2
import Mathlib.Tactic.Conv

/-!
# The polynomial-time kit: integers

The repository encodes an integer $z$ by the canonical encoding of the pair
$([z < 0], |z|) \in \mathrm{Bool} \times \mathbb{N}$, a sign bit followed by the magnitude in
binary (`MetaMathlibExt.SemialgebraicInstance`). This module proves that this encoding is
polynomial-time decodable (`Decodable ℤ`) and gives closure lemmas for
`MetaMathlibExt.ComplexityTheory.IsPolyTime` of the integer operations: conversions between an
integer and its sign and magnitude, the cast from natural numbers, `Int.toNat`, `Int.natAbs`,
negation, addition, subtraction, multiplication, Euclidean division, comparisons and sums of
lists. It also gives the encoding length of an integer and the encoding of the empty list.

Each operation is reduced to natural-number arithmetic on magnitudes, with a case analysis on
the signs (`polyIf`). The decoder accepts the pair $(\mathrm{true}, 0)$, which is not canonical,
so the canonicalizer rewrites it to the encoding of $0$.
-/

@[expose] public section

namespace Cslib.Complexity.PolyTimeKit

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability
open Cslib.Complexity.PolynomialEncoding.StreamScan Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)

variable {α β γ : Type} [BitstringEncoding α] [BitstringEncoding β] [BitstringEncoding γ]

/-! ### The encoding -/

-- The canonical encoding of $z \in \mathbb{Z}$ is the canonical encoding of the pair $([z < 0],
-- |z|) \in \mathrm{Bool} \times \mathbb{N}$.
private theorem bitEncode_int (z : ℤ) : bitEncode z = bitEncode (decide (z < 0), z.natAbs) := rfl

/-- **Encoding of the empty list.** For a type $\beta$ with a canonical bitstring encoding, the
empty list over $\beta$ is encoded by the empty bit string. -/
@[simp] theorem bitEncode_nil : bitEncode ([] : List β) = [] := rfl

/-- **Encoding length of an integer.** The canonical encoding of $z \in \mathbb{Z}$ has
$\mathrm{size}(|z|) + 3$ bits, where $\mathrm{size}(m)$ is the number of binary digits of $m$, the
least $k$ with $m < 2^k$. -/
theorem length_bitEncode_int (z : ℤ) : (bitEncode z).length = z.natAbs.size + 3 := by
  simp only [bitEncode_int, length_bitEncode_prod, length_bitEncode_bool,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem bitDecode_int (x : List Bool) :
    bitDecode (α := ℤ) x =
      (bitDecode (α := Bool × ℕ) x).map fun p => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ) := rfl

-- Rewrites the encoding of a sign–magnitude pair into the encoding of the integer it denotes:
-- only the pair `(true, 0)` changes, into the encoding of `0`.
private def intCanon (x : List Bool) : List Bool :=
  if (afterFrame x).isEmpty then delimit [false] else x

private theorem poly_intCanon : IsPolyTime intCanon :=
  polyIte (polyAfterFrame.comp polyIsEmpty) (polyConst (delimit [false])) isPolyTime_id

private theorem intCanon_bitEncode (s : Bool) (m : ℕ) :
    intCanon (bitEncode (s, m)) = bitEncode (if s then -(m : ℤ) else (m : ℤ)) := by
  rw [bitEncode_int]
  change (if (afterFrame (delimit [s] ++ encodeNat m)).isEmpty then delimit [false]
    else delimit [s] ++ encodeNat m) =
      delimit [decide ((if s then -(m : ℤ) else (m : ℤ)) < 0)] ++
        encodeNat (if s then -(m : ℤ) else (m : ℤ)).natAbs
  rw [afterFrame_delimit]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · cases s <;> simp [MetaMathlibExt.TM2Recursive.encodeNat_zero]
  · have he : (encodeNat m).isEmpty = false := by
      rw [MetaMathlibExt.TM2Recursive.encodeNat_eq_cons hm.ne']
      rfl
    have h1 : decide (-(m : ℤ) < 0) = true := decide_eq_true (by omega)
    have h2 : decide ((m : ℤ) < 0) = false := decide_eq_false (by omega)
    have h3 : (-(m : ℤ)).natAbs = m := by omega
    have h4 : (m : ℤ).natAbs = m := by omega
    rw [he]
    cases s <;> simp only [Bool.false_eq_true, ↓reduceIte, h1, h2, h3, h4]

/-- **The integers are polynomial-time decodable.** With the repository's sign–magnitude encoding,
$\mathbb{Z}$ is a polynomial-time decodable type. -/
instance instDecodableInt : Decodable ℤ where
  nonempty := ⟨0⟩
  isSome := by
    convert Decodable.isSome (α := Bool × ℕ) using 2 with x
    rw [bitDecode_int, Option.isSome_map]
  canon := by
    obtain ⟨c, hc, hce⟩ := Decodable.canon (α := Bool × ℕ)
    refine ⟨fun x => intCanon (c x), hc.comp poly_intCanon, fun x z h => ?_⟩
    rw [bitDecode_int] at h
    obtain ⟨⟨s, m⟩, hsm, rfl⟩ := Option.map_eq_some_iff.mp h
    change intCanon (c x) = _
    rw [hce x (s, m) hsm]
    exact intCanon_bitEncode s m

/-! ### Sign and magnitude -/

-- If $f : \alpha \to \mathbb{Z}$ is polynomial-time computable, then so is $a \mapsto ([f(a) < 0],
-- |f(a)|)$.
private theorem polySignMagnitudeInt {f : α → ℤ} (hf : IsPolyTime f) :
    IsPolyTime fun a => (decide (f a < 0), (f a).natAbs) :=
  IsPolyTime.comp (g := fun z : ℤ => (decide (z < 0), z.natAbs)) hf
    (polyEncoded isPolyTime_id fun _ => rfl)

-- If $f : \alpha \to \mathrm{Bool} \times \mathbb{N}$ is polynomial-time computable, then so is the
-- map sending $a$ with $f(a) = (s, m)$ to $-m$ when $s$ is true and to $m$ otherwise.
private theorem polyOfSignMagnitudeInt {f : α → Bool × ℕ} (hf : IsPolyTime f) :
    IsPolyTime fun a => if (f a).1 then -((f a).2 : ℤ) else ((f a).2 : ℤ) :=
  IsPolyTime.comp (g := fun p : Bool × ℕ => if p.1 then -(p.2 : ℤ) else (p.2 : ℤ)) hf
    (polyEncoded poly_intCanon fun p => intCanon_bitEncode p.1 p.2)

-- The integer with sign `q.1` and magnitude `q.2`.
private def ofSignMag (q : Bool × ℕ) : ℤ := if q.1 then -(q.2 : ℤ) else (q.2 : ℤ)

private theorem int_signMag (z : ℤ) :
    z = if decide (z < 0) then -(z.natAbs : ℤ) else (z.natAbs : ℤ) := by
  by_cases h : z < 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true] <;> omega

private theorem polySignMag : IsPolyTime fun z : ℤ => (decide (z < 0), z.natAbs) :=
  polySignMagnitudeInt isPolyTime_id

/-! ### Casts and unary operations -/

private theorem polyCast : IsPolyTime fun n : ℕ => (n : ℤ) := by
  convert polyOfSignMagnitudeInt (polyProd (isPolyTime_const false) (isPolyTime_id (α := ℕ)))
    using 2 with n
  simp

/-- **The cast from naturals to integers is polynomial-time.** If $f : \alpha \to \mathbb{N}$ is
polynomial-time computable, then so is $a \mapsto f(a) \in \mathbb{Z}$. -/
theorem polyCastInt {f : α → ℕ} (hf : IsPolyTime f) : IsPolyTime fun a => ((f a : ℕ) : ℤ) :=
  IsPolyTime.comp (g := fun n : ℕ => (n : ℤ)) hf polyCast

-- If $f : \alpha \to \mathbb{Z}$ is polynomial-time computable, then so is $a \mapsto |f(a)| \in
-- \mathbb{N}$ (`Int.natAbs`).
private theorem polyNatAbsInt {f : α → ℤ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).natAbs :=
  polySnd (polySignMagnitudeInt hf)

private theorem toNat_signMag (z : ℤ) : z.toNat = if decide (z < 0) then 0 else z.natAbs := by
  by_cases h : z < 0 <;> simp only [h, decide_true, decide_false, ↓reduceIte,
    Bool.false_eq_true] <;> omega

private theorem polyToNat : IsPolyTime fun z : ℤ => z.toNat := by
  convert polyIf (polyFst polySignMag) (isPolyTime_const 0) (polySnd polySignMag) using 2 with z
  exact toNat_signMag z

/-- **The truncation to naturals is polynomial-time.** If $f : \alpha \to \mathbb{Z}$ is
polynomial-time computable, then so is $a \mapsto \max(f(a), 0) \in \mathbb{N}$. -/
theorem polyToNatInt {f : α → ℤ} (hf : IsPolyTime f) : IsPolyTime fun a => (f a).toNat :=
  IsPolyTime.comp (g := Int.toNat) hf polyToNat

private theorem neg_signMag (z : ℤ) : -z = ofSignMag (!decide (z < 0), z.natAbs) := by
  conv_lhs => rw [int_signMag z]
  generalize decide (z < 0) = s
  cases s <;> simp [ofSignMag]

private theorem polyNeg : IsPolyTime fun z : ℤ => -z := by
  convert polyOfSignMagnitudeInt (polyProd (polyNot (polyFst polySignMag)) (polySnd polySignMag))
    using 2 with z
  exact neg_signMag z

/-- **Negation is polynomial-time.** If $f : \alpha \to \mathbb{Z}$ is polynomial-time
computable, then so is $a \mapsto -f(a)$. -/
theorem polyNegInt {f : α → ℤ} (hf : IsPolyTime f) : IsPolyTime fun a => -f a :=
  IsPolyTime.comp (g := fun z : ℤ => -z) hf polyNeg

/-! ### Addition, subtraction and multiplication -/

private theorem add_signMag (z₁ z₂ : ℤ) :
    z₁ + z₂ = ofSignMag (if decide (z₁ < 0) then
      (if decide (z₂ < 0) then (true, z₁.natAbs + z₂.natAbs) else
        (decide (z₂.natAbs < z₁.natAbs), z₁.natAbs - z₂.natAbs + (z₂.natAbs - z₁.natAbs)))
      else (if decide (z₂ < 0) then
        (decide (z₁.natAbs < z₂.natAbs), z₁.natAbs - z₂.natAbs + (z₂.natAbs - z₁.natAbs))
        else (false, z₁.natAbs + z₂.natAbs))) := by
  conv_lhs => rw [int_signMag z₁, int_signMag z₂]
  generalize decide (z₁ < 0) = s₁
  generalize decide (z₂ < 0) = s₂
  generalize z₁.natAbs = m₁
  generalize z₂.natAbs = m₂
  cases s₁ <;> cases s₂ <;>
    simp only [ofSignMag, ↓reduceIte, Bool.false_eq_true, decide_eq_true_eq] <;>
    (try split_ifs) <;> omega

private theorem polyAdd : IsPolyTime fun p : ℤ × ℤ => p.1 + p.2 := by
  have s₁ : IsPolyTime fun p : ℤ × ℤ => decide (p.1 < 0) :=
    polyFst (polySignMagnitudeInt (polyFst isPolyTime_id))
  have s₂ : IsPolyTime fun p : ℤ × ℤ => decide (p.2 < 0) :=
    polyFst (polySignMagnitudeInt (polySnd isPolyTime_id))
  have m₁ : IsPolyTime fun p : ℤ × ℤ => p.1.natAbs := polyNatAbsInt (polyFst isPolyTime_id)
  have m₂ : IsPolyTime fun p : ℤ × ℤ => p.2.natAbs := polyNatAbsInt (polySnd isPolyTime_id)
  have hsum := polyAddNat m₁ m₂
  have hdiff := polyAddNat (polySubNat m₁ m₂) (polySubNat m₂ m₁)
  convert polyOfSignMagnitudeInt (polyIf s₁
    (polyIf s₂ (polyProd (isPolyTime_const true) hsum) (polyProd (polyLtNat m₂ m₁) hdiff))
    (polyIf s₂ (polyProd (polyLtNat m₁ m₂) hdiff) (polyProd (isPolyTime_const false) hsum)))
    using 2 with p
  exact add_signMag p.1 p.2

/-- **Integer addition is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type. If
$f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is
$a \mapsto f(a) + g(a)$. -/
theorem polyAddInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a + g a :=
  IsPolyTime.comp (g := fun p : ℤ × ℤ => p.1 + p.2) (polyProd hf hg) polyAdd

/-- **Integer subtraction is polynomial-time.** Let $\alpha$ be a polynomial-time decodable type.
If $f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is
$a \mapsto f(a) - g(a)$. -/
theorem polySubInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a - g a := by
  simpa only [sub_eq_add_neg] using polyAddInt hf (polyNegInt hg)

private theorem mul_signMag (z₁ z₂ : ℤ) :
    z₁ * z₂ = ofSignMag (if decide (z₁ < 0) then !decide (z₂ < 0) else decide (z₂ < 0),
      z₁.natAbs * z₂.natAbs) := by
  conv_lhs => rw [int_signMag z₁, int_signMag z₂]
  generalize decide (z₁ < 0) = s₁
  generalize decide (z₂ < 0) = s₂
  generalize z₁.natAbs = m₁
  generalize z₂.natAbs = m₂
  cases s₁ <;> cases s₂ <;> simp [ofSignMag]

private theorem polyMul : IsPolyTime fun p : ℤ × ℤ => p.1 * p.2 := by
  have s₁ : IsPolyTime fun p : ℤ × ℤ => decide (p.1 < 0) :=
    polyFst (polySignMagnitudeInt (polyFst isPolyTime_id))
  have s₂ : IsPolyTime fun p : ℤ × ℤ => decide (p.2 < 0) :=
    polyFst (polySignMagnitudeInt (polySnd isPolyTime_id))
  have m₁ : IsPolyTime fun p : ℤ × ℤ => p.1.natAbs := polyNatAbsInt (polyFst isPolyTime_id)
  have m₂ : IsPolyTime fun p : ℤ × ℤ => p.2.natAbs := polyNatAbsInt (polySnd isPolyTime_id)
  convert polyOfSignMagnitudeInt (polyProd (polyIf s₁ (polyNot s₂) s₂) (polyMulNat m₁ m₂))
    using 2 with p
  exact mul_signMag p.1 p.2

/-- **Integer multiplication is polynomial-time.** Let $\alpha$ be a polynomial-time decodable
type. If $f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is
$a \mapsto f(a) g(a)$. -/
theorem polyMulInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a * g a :=
  IsPolyTime.comp (g := fun p : ℤ × ℤ => p.1 * p.2) (polyProd hf hg) polyMul

/-! ### Comparisons -/

/-- **The strict order test on integers is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type. If $f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is the
test $a \mapsto [f(a) < g(a)]$. -/
theorem polyLtInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a < g a) := by
  convert polyFst (polySignMagnitudeInt (polySubInt hf hg)) using 2 with a
  simp [sub_neg]

/-- **The order test on integers is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type. If $f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is the
test $a \mapsto [f(a) \le g(a)]$. -/
theorem polyLeInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => decide (f a ≤ g a) := by
  convert polyNot (polyLtInt hg hf) using 2 with a
  rw [← decide_not]; simp only [not_lt]

/-! ### Sums -/

omit [BitstringEncoding β] in
private theorem natAbs_sum_lt (h : β → ℤ) (M : ℕ) : ∀ L : List β,
    (∀ b ∈ L, (h b).natAbs < 2 ^ M) → (L.map h).sum.natAbs < 2 ^ (M + L.length)
  | [], _ => by simp
  | b :: L, hL => by
    have hb := hL b (by simp)
    have ih := natAbs_sum_lt h M L fun x hx => hL x (by simp [hx])
    have hle : 2 ^ M ≤ 2 ^ (M + L.length) := Nat.pow_le_pow_right two_pos (by omega)
    simp only [List.map_cons, List.sum_cons, List.length_cons, ← Nat.add_assoc, pow_succ]
    have := Int.natAbs_add_le (h b) (L.map h).sum
    omega

omit [BitstringEncoding β] in
private theorem foldl_add_eq_sum (h : β → ℤ) (L : List β) :
    L.foldl (fun acc b => acc + h b) 0 = (L.map h).sum := by
  rw [List.sum_eq_foldl, List.foldl_map]

-- Let $\alpha$, $\beta$ and $\gamma$ be polynomial-time decodable types. If $c : \alpha \to
-- \gamma$, $l : \alpha \to \mathrm{List}\ \beta$ and $g : \gamma \times \beta \to \mathbb{Z}$ are
-- polynomial-time computable, then so is $a \mapsto \sum_{b \in l(a)} g(c(a), b)$.
private theorem polyListSumMapInt [Decodable α] [Decodable β] [Decodable γ] {c : α → γ}
    {l : α → List β} {g : γ × β → ℤ} (hc : IsPolyTime c) (hl : IsPolyTime l)
    (hg : IsPolyTime g) : IsPolyTime fun a => ((l a).map fun b => g (c a, b)).sum := by
  obtain ⟨qc, hqc⟩ := polyLengthBound hc
  obtain ⟨ql, hql⟩ := polyLengthBound hl
  obtain ⟨qg, hqg⟩ := polyLengthBound hg
  -- Every term has magnitude below `2 ^ M a`.
  have hterm : ∀ a, ∀ b ∈ l a, (g (c a, b)).natAbs.size ≤
      qg.eval (2 * qc.eval (bitEncode a).length + 1 + ql.eval (bitEncode a).length) := by
    intro a b hb
    have h1 := hqg (c a, b)
    simp only [length_bitEncode_prod, length_bitEncode_int] at h1
    have h2 := length_bitEncode_le_of_mem hb
    have h3 := hql a
    have h4 := hqc a
    have h5 := TM2Composition.eval_mono qg (show 2 * (bitEncode (c a)).length + 1 +
      (bitEncode b).length ≤ 2 * qc.eval (bitEncode a).length + 1 +
        ql.eval (bitEncode a).length by omega)
    omega
  have h := polyFoldl (c := c) (l := l) (init := fun _ => (0 : ℤ))
    (f := fun t : γ × ℤ × β => t.2.1 + g (t.1, t.2.2)) hc hl (isPolyTime_const 0)
    (polyAddInt (polyFst (polySnd isPolyTime_id))
      (IsPolyTime.comp (polyProd (polyFst isPolyTime_id) (polySnd (polySnd isPolyTime_id))) hg))
    (qg.comp (Polynomial.C 2 * qc + 1 + ql) + ql + Polynomial.C 3) (fun a j _ => by
      change (bitEncode (((l a).take j).foldl (fun acc b => acc + g (c a, b)) 0)).length ≤ _
      rw [foldl_add_eq_sum, length_bitEncode_int]
      have hlt := natAbs_sum_lt (fun b => g (c a, b))
        (qg.eval (2 * qc.eval (bitEncode a).length + 1 + ql.eval (bitEncode a).length))
        ((l a).take j) fun b hb => Nat.size_le.mp (hterm a b (List.mem_of_mem_take hb))
      rw [← Nat.size_le] at hlt
      have hlen : ((l a).take j).length ≤ ql.eval (bitEncode a).length :=
        (List.take_sublist j (l a)).length_le.trans
          ((length_le_length_bitEncode _).trans (hql a))
      simp only [Polynomial.eval_add, Polynomial.eval_comp, Polynomial.eval_mul,
        Polynomial.eval_C, Polynomial.eval_one]
      omega)
  convert h using 2 with a
  change _ = (l a).foldl (fun acc b => acc + g (c a, b)) 0
  rw [foldl_add_eq_sum]

/-- **Sums of lists of integers are polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type. If $l : \alpha \to \mathrm{List}\ \mathbb{Z}$ is polynomial-time computable, then
so is $a \mapsto \sum_{z \in l(a)} z$. -/
theorem polyListSumInt [Decodable α] {l : α → List ℤ} (hl : IsPolyTime l) :
    IsPolyTime fun a => (l a).sum := by
  have h := polyListSumMapInt (c := fun a => a) (g := fun t : α × ℤ => t.2) isPolyTime_id hl
    (polySnd isPolyTime_id)
  convert h using 2 with a
  simp

/-! ### Division and remainder -/

private theorem natAbs_pos_of_neg {z : ℤ} : decide (z < 0) = true → 0 < z.natAbs := by
  intro h
  simp only [decide_eq_true_eq] at h
  omega

private theorem ediv_signMag (z₁ z₂ : ℤ) :
    z₁ / z₂ = ofSignMag (if decide (z₁ < 0) then !decide (z₂ < 0) else decide (z₂ < 0),
      if z₂.natAbs = 0 then 0 else if decide (z₁ < 0) then (z₁.natAbs - 1) / z₂.natAbs + 1
        else z₁.natAbs / z₂.natAbs) := by
  have hpos := natAbs_pos_of_neg (z := z₁)
  conv_lhs => rw [int_signMag z₁, int_signMag z₂]
  generalize decide (z₁ < 0) = s₁ at hpos ⊢
  generalize decide (z₂ < 0) = s₂
  generalize z₁.natAbs = m₁ at hpos ⊢
  generalize z₂.natAbs = m₂
  rcases Nat.eq_zero_or_pos m₂ with rfl | hm₂
  · cases s₁ <;> cases s₂ <;> simp [ofSignMag]
  have hne : m₂ ≠ 0 := hm₂.ne'
  have key (hm₁ : 0 < m₁) : -(m₁ : ℤ) / (m₂ : ℤ) = -((((m₁ - 1) / m₂ : ℕ) : ℤ) + 1) := by
    have h1 : -(m₁ : ℤ) = Int.negSucc (m₁ - 1) := by rw [Int.negSucc_eq]; omega
    rw [h1, Int.negSucc_ediv _ (by exact_mod_cast hm₂), Int.natCast_div]
    rfl
  cases s₁
  · cases s₂ <;> simp [ofSignMag, hne, Int.ediv_neg]
  · cases s₂ <;> simp [ofSignMag, hne, Int.ediv_neg, key (hpos rfl)]

private theorem polyEdiv : IsPolyTime fun p : ℤ × ℤ => p.1 / p.2 := by
  have s₁ : IsPolyTime fun p : ℤ × ℤ => decide (p.1 < 0) :=
    polyFst (polySignMagnitudeInt (polyFst isPolyTime_id))
  have s₂ : IsPolyTime fun p : ℤ × ℤ => decide (p.2 < 0) :=
    polyFst (polySignMagnitudeInt (polySnd isPolyTime_id))
  have m₁ : IsPolyTime fun p : ℤ × ℤ => p.1.natAbs := polyNatAbsInt (polyFst isPolyTime_id)
  have m₂ : IsPolyTime fun p : ℤ × ℤ => p.2.natAbs := polyNatAbsInt (polySnd isPolyTime_id)
  convert polyOfSignMagnitudeInt (polyProd (polyIf s₁ (polyNot s₂) s₂)
    (polyIfProp (polyEqNat m₂ (isPolyTime_const 0)) (isPolyTime_const 0)
      (polyIf s₁ (polyAddNat (polyDivNat (polyPredNat m₁) m₂) (isPolyTime_const 1))
        (polyDivNat m₁ m₂)))) using 2 with p
  exact ediv_signMag p.1 p.2

/-- **Euclidean division of integers is polynomial-time.** Let $\alpha$ be a polynomial-time
decodable type. If $f, g : \alpha \to \mathbb{Z}$ are polynomial-time computable, then so is
the map sending $a$ to the Euclidean quotient of $f(a)$ by $g(a)$: for $g(a) \ne 0$, the integer
$q$ with $f(a) = q g(a) + r$ and $0 \le r < |g(a)|$, and $0$ when $g(a) = 0$. -/
theorem polyEdivInt [Decodable α] {f g : α → ℤ} (hf : IsPolyTime f) (hg : IsPolyTime g) :
    IsPolyTime fun a => f a / g a :=
  IsPolyTime.comp (g := fun p : ℤ × ℤ => p.1 / p.2) (polyProd hf hg) polyEdiv

end Cslib.Complexity.PolyTimeKit
