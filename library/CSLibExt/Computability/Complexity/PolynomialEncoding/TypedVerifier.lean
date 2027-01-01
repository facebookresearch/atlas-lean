/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.MapFirst
import CSLibExt.Computability.Complexity.PolyTime.Arithmetic
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import MathlibExt.Computability.TuringMachine.Recursive.OfTM2

/-!
# Polynomial-time verifiers written as typed programs

A verifier for a decision problem can be written as a Boolean program on the decoded instance and
the decoded certificate, built from the raw polynomial-time maps
(`Cslib.Complexity.PolynomialEncoding.PolyRaw`) of
`CSLibExt/Computability/Complexity/PolynomialEncoding/PolyRaw.lean`. This module adds operations
that such programs use, and derives membership in NP from a verifier of this kind.

## Main declarations

* `PolyRaw.natPowMod`: modular powers of natural numbers.
* `PolyRaw.listSum`, `PolyRaw.listProd`: sums and products of lists of natural numbers.
* `PolyRaw.listPairwise`: a test on every two elements of a list in order, with a shared context.
* `mem_NP_of_polyRaw`: a decision problem with a raw polynomial-time verifier on decoded values,
  sound and complete for polynomially short certificates, belongs to NP.

Source: derived here.
-/

public section

namespace Cslib.Complexity.PolynomialEncoding

open MetaMathlibExt ComplexityTheory BitstringEncoding Computability

namespace PolyRaw

open MetaMathlibExt.TM2Recursive (bitsVal bitsVal_encodeNat)

variable {α δ : Type} [BitstringEncoding α] [BitstringEncoding δ]

/-! ### Modular powers -/

-- One step of square-and-multiply modulo `m + 1` on a state `(m, b, r)`, for one exponent bit.
private def powStep (s : (ℕ × ℕ × ℕ) × Bool) : ℕ × ℕ × ℕ :=
  (s.1.1, s.1.2.1 * s.1.2.1 % (s.1.1 + 1),
    if s.2 then s.1.2.2 * s.1.2.1 % (s.1.1 + 1) else s.1.2.2)

private theorem powStep_foldl (l : List Bool) (m b r : ℕ) :
    ∃ b' r', l.foldl (fun s x => powStep (s, x)) (m, b, r) = (m, b', r') ∧
      b' ≤ max b m ∧ r' ≤ max r m ∧ (r' : ZMod (m + 1)) = r * b ^ bitsVal l := by
  induction l generalizing b r with
  | nil => exact ⟨b, r, rfl, le_max_left _ _, le_max_left _ _, by simp [bitsVal]⟩
  | cons x l ih =>
    have hm (k : ℕ) : k % (m + 1) ≤ m := Nat.le_of_lt_succ (Nat.mod_lt _ m.succ_pos)
    obtain ⟨b', r', he, hb, hr, hv⟩ := ih (b * b % (m + 1)) (if x then r * b % (m + 1) else r)
    refine ⟨b', r', he, hb.trans (max_le ((hm _).trans (le_max_right _ _)) (le_max_right _ _)),
      hr.trans (max_le ?_ (le_max_right _ _)), hv.trans ?_⟩
    · split
      · exact (hm _).trans (le_max_right _ _)
      · exact le_max_left _ _
    · have hx : bitsVal (x :: l) = 2 * bitsVal l + cond x 1 0 := rfl
      rw [hx, ZMod.natCast_mod, Nat.cast_mul, pow_add, pow_mul, pow_two]
      cases x <;> simp [mul_comm, mul_left_comm, mul_assoc]

/-- **Modular powers of raw polynomial-time maps to natural numbers.** If $b, e, n : \alpha \to
\mathbb{N}$ are raw polynomial-time and $n(a) \ne 0$ for every $a$, then
$a \mapsto b(a)^{e(a)} \bmod n(a)$ is raw polynomial-time.

Source: derived here. -/
theorem natPowMod {b e n : α → ℕ} (hb : PolyRaw b) (he : PolyRaw e) (hn : PolyRaw n)
    (h0 : ∀ a, n a ≠ 0) : PolyRaw (fun a => b a ^ e a % n a) := by
  have hs : PolyRaw powStep := by
    have hm : PolyRaw (fun s : (ℕ × ℕ × ℕ) × Bool => s.1.1) := comp fst fst
    have hbr : PolyRaw (fun s : (ℕ × ℕ × ℕ) × Bool => s.1.2) := comp fst snd
    have hm' := natAdd hm (const 1)
    exact pair hm (pair (BinaryNatGcd.mod2 (natMul (comp hbr fst) (comp hbr fst)) hm')
      (ite snd (BinaryNatGcd.mod2 (natMul (comp hbr snd) (comp hbr fst)) hm') (comp hbr snd)))
  have hf := foldl hs (Polynomial.C 3 * Polynomial.X) fun ⟨m, b, r⟩ l => by
    obtain ⟨b', r', h, hb, hr, -⟩ := powStep_foldl l m b r
    have hmax (x y : ℕ) : (max x y).size ≤ x.size + y.size := by
      rcases max_choice x y with h | h <;> rw [h] <;> omega
    have hb' := (Nat.size_le_size hb).trans (hmax b m)
    have hr' := (Nat.size_le_size hr).trans (hmax r m)
    rw [h]
    simp only [encode_pair, List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
    omega
  have h := comp (comp (pair (pair (natSub hn (const 1)) (pair hb (const 1)))
    (comp he (of_nat PolyTime.natBits))) hf) snd_snd
  refine (BinaryNatGcd.mod2 h hn).congr fun a => ?_
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero (h0 a)
  obtain ⟨b', r', h, -, -, hv⟩ := powStep_foldl (encodeNat (e a)) m (b a) 1
  simp only [hm, Nat.succ_eq_add_one, Nat.add_sub_cancel, h]
  rw [← ZMod.natCast_eq_natCast_iff', hv, bitsVal_encodeNat]
  simp

/-! ### Sums and products of lists -/

private theorem size_foldl {op : ℕ → ℕ → ℕ} (hop : ∀ a b, (op a b).size ≤ a.size + b.size + 1)
    (l : List ℕ) (c : ℕ) : (l.foldl op c).size ≤ c.size + (bitEncode l).length := by
  induction l generalizing c with
  | nil => simp
  | cons b l ih =>
    have h₁ := ih (op c b)
    have h₂ := hop c b
    simp only [List.foldl_cons, encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode] at h₁ ⊢
    omega

private theorem foldlNat {op : ℕ → ℕ → ℕ} (ho : PolyRaw (fun p : ℕ × ℕ => op p.1 p.2))
    (hop : ∀ a b, (op a b).size ≤ a.size + b.size + 1) (c : ℕ) {l : α → List ℕ}
    (hl : PolyRaw l) : PolyRaw (fun a => (l a).foldl op c) := by
  have hf := foldl (f := fun p => op p.1 p.2) ho Polynomial.X fun c l => by
    have h : (l.foldl (fun c a => op c a) c).size ≤ _ := size_foldl hop l c
    simp only [Polynomial.eval_X, encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega
  exact comp (f := fun a => (c, l a)) (pair (const c) hl) hf

-- If `l` is a raw polynomial-time map to lists of natural numbers, then so is the map sending `a`
-- to the sum of `l a`.
/-- Composing a `PolyRaw` map to lists of naturals with `List.sum` gives a `PolyRaw` map. -/
theorem listSum {l : α → List ℕ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).sum) := by
  refine (foldlNat (op := (· + ·)) (natAdd fst snd) (fun a b => ?_) 0 hl).congr fun a =>
    List.sum_eq_foldl.symm
  rw [Nat.size_le, pow_succ, pow_add]
  have ha := Nat.lt_size_self a
  have hb := Nat.lt_size_self b
  nlinarith [Nat.one_le_two_pow (n := a.size), Nat.one_le_two_pow (n := b.size)]

-- If `l` is a raw polynomial-time map to lists of natural numbers, then so is the map sending `a`
-- to the product of `l a`.
/-- Composing a `PolyRaw` map to lists of naturals with `List.prod` gives a `PolyRaw` map. -/
theorem listProd {l : α → List ℕ} (hl : PolyRaw l) : PolyRaw (fun a => (l a).prod) := by
  refine (foldlNat (op := (· * ·)) (natMul fst snd) (fun a b => ?_) 1 hl).congr fun a =>
    List.prod_eq_foldl.symm
  refine (Nat.size_le.2 ?_).trans (Nat.le_succ _)
  rw [pow_add]
  exact Nat.mul_lt_mul'' (Nat.lt_size_self a) (Nat.lt_size_self b)

/-! ### Tests over lists -/

-- If a map `h` to lists and the test `R a x y` are raw polynomial-time, then so is the test whether
-- `R a x y` is true whenever `x` comes before `y` in `h a`.
/-- For `PolyRaw` list and test functions, checking all pairs in list order is `PolyRaw`. -/
theorem listPairwise {h : α → List δ} {R : α → δ → δ → Bool} (hh : PolyRaw h)
    (hR : PolyRaw (fun p : (α × δ) × δ => R p.1.1 p.1.2 p.2)) :
    PolyRaw (fun a => decide ((h a).Pairwise fun x y => R a x y = true)) := by
  have hz : PolyRaw (fun a => (h a).zipIdx) := comp hh zipIdx
  have hx : PolyRaw (fun p : (α × (δ × ℕ)) × (δ × ℕ) => p.1.2) := comp fst snd
  have hlt : PolyRaw (fun p : (α × (δ × ℕ)) × (δ × ℕ) => decide (p.1.2.2 < p.2.2)) :=
    comp (pair (comp hx snd) (comp snd snd)) natLt
  have hr : PolyRaw (fun p : (α × (δ × ℕ)) × (δ × ℕ) => R p.1.1 p.1.2.1 p.2.1) :=
    comp (f := fun p : (α × (δ × ℕ)) × (δ × ℕ) => ((p.1.1, p.1.2.1), p.2.1))
      (pair (pair (comp fst fst) (comp hx fst)) (comp snd fst)) hR
  have hin := all_comp (l := fun p : α × (δ × ℕ) => (h p.1).zipIdx)
    (p := fun p y => !decide (p.2.2 < y.2) || R p.1 p.2.1 y.1) (comp fst hz)
    (boolOp (fun s t => !s || t) hlt hr)
  refine (all_comp (p := fun a x => (h a).zipIdx.all fun y => !decide (x.2 < y.2) || R a x.1 y.1)
    hz hin).congr fun a => ?_
  rw [Bool.eq_iff_iff]
  simp only [List.all_eq_true, decide_eq_true_eq, List.pairwise_iff_getElem, Prod.forall,
    List.mem_zipIdx_iff_getElem?, List.getElem?_eq_some_iff, Bool.or_eq_true, Bool.not_eq_true',
    decide_eq_false_iff_not]
  constructor
  · intro H i j hi hj hij
    exact (H _ i ⟨hi, rfl⟩ _ j ⟨hj, rfl⟩).resolve_left (not_not.2 hij)
  · intro H x i ⟨hi, hx⟩ y j ⟨hj, hy⟩
    rw [← hx, ← hy]
    exact (em (i < j)).elim (fun hij => .inr (H i j hi hj hij)) .inl

end PolyRaw

/-! ### Membership in NP -/

open StreamScan FrameLoop

/-- **Membership in NP from a verifier on decoded values.** Let $\alpha$ and $\beta$ be types with
canonical bitstring encodings, both written $e$, that are polynomial-time canonicalizable and
polynomial-time decodable. Let $P$ be a predicate on $\alpha$, let the decision problem $L$ accept
exactly the bit strings that decode as some $a \in \alpha$ with $P(a)$, and let the test
$V : \alpha \times \beta \to \mathrm{Bool}$ be raw polynomial-time. Suppose that $P(a)$ holds
whenever $V(a, b)$ is true for some $b$, and that for some polynomial $q$ with natural-number
coefficients every $a$ with $P(a)$ has a $b$ for which $V(a, b)$ is true and
$|e(b)| \le q(|e(a)|)$. Then $L$ belongs to NP.

Source: derived here. -/
theorem mem_NP_of_polyRaw {α β : Type} [BitstringEncoding α] [BitstringEncoding β]
    (hα : PolyCanonical α) (hα' : PolyDecodable α) (hβ : PolyCanonical β) (hβ' : PolyDecodable β)
    {L : DecisionProblem} {P : α → Prop}
    (hL : ∀ x, L x = true ↔ ∃ a, bitDecode x = some a ∧ P a) {V : α × β → Bool} (hV : PolyRaw V)
    (hsound : ∀ a b, V (a, b) = true → P a) (q : Polynomial ℕ)
    (hcomplete : ∀ a, P a → ∃ b, V (a, b) = true ∧
      (bitEncode b).length ≤ q.eval (bitEncode a).length) : L ∈ NP := by
  have hu : IsPolyTime unframeBits := polyBlocks _ _ _
  have hp : IsPolyTime fun z : List Bool × List Bool => delimit z.1 ++ z.2 :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw
      (polyPack (polyFirstFrame.comp hu) (polyAfterFrame.comp hu)) fun z => by
        simp only [PolyRaw.encode_prod, Function.comp_apply, firstFrame_delimit,
          afterFrame_delimit, unframeBits_encode]
  have hR := hp.comp (PolyRaw.decodeElim (polyCanonical_prod hα hβ) (polyDecodable_prod hα' hβ')
    hV false)
  obtain ⟨C, hC, hCe⟩ := hα
  obtain ⟨r, hr⟩ := hC.length_bound
  refine ⟨q.comp r, _, hR, fun x => (hL x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, hP⟩
    obtain ⟨b, hb, hlen⟩ := hcomplete a hP
    refine ⟨bitEncode b, ?_, ?_⟩
    · rw [Polynomial.eval_comp]
      exact hlen.trans (TM2Composition.eval_mono q (hCe x a ha ▸ hr x))
    · have h : bitDecode (delimit x ++ bitEncode b) = some (a, b) := by
        change (match undelimit (delimit x ++ bitEncode b) with
          | none => none
          | some (block, rest) => match bitDecode (α := α) block, bitDecode (α := β) rest with
            | some a, some b => some (a, b)
            | _, _ => none) = _
        simp [ha]
      simp [h, hb]
  · rintro ⟨w, -, hw⟩
    rw [Function.comp_apply] at hw
    cases h : bitDecode (α := α × β) (delimit x ++ w) with
    | none => simp [h] at hw
    | some p =>
      have ha := (decode_pair_fields h).1
      rw [firstFrame_delimit] at ha
      exact ⟨p.1, ha, hsound p.1 p.2 (by simpa [h] using hw)⟩

end Cslib.Complexity.PolynomialEncoding
