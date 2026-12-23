/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Classes
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatArith
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialSpaceSum
import CSLibExt.Computability.Complexity.QuantumGates.PathSumGap
import MathlibExt.Computability.TuringMachine.Composition

/-!
# BQP is contained in PSPACE

Every bounded-error quantum polynomial-time language is in polynomial space:
the acceptance probability is a sum over exponentially many paths (the Feynman
path integral), and the sum can be accumulated one path at a time in polynomial
space, since each path's amplitude is a product of polynomially many gate
entries with rational real and imaginary parts.

## Outline of the proof

A path starts in a basis state and goes through the gates from the last one to the first. In each
gate it chooses a column of the gate's matrix, which determines the next basis state. Its weight is
the product of the entries it meets, each times a common denominator of its gate, if it ends in the
initial basis state, and `0` otherwise. The weights of the `4 ^ (number of gates)` paths from a
basis state add up to the final amplitude of that state times the product `P` of the denominators
(`sum_final`). So the products of one weight and the conjugate of another, with a sign for the
output qubit, add up over all pairs of paths with the same start to `P ^ 2 * (2 * p - 1)`, where
`p` is the acceptance probability (`sum_weight`, for unitary gates). The sign of this sum decides
the language. Its terms are computed in polynomial time, so the language is in `PSPACE` by
`Cslib.Complexity.PolynomialSpaceSum.mem_PSPACE_of_sum_lt_sum`.

Source:
E. Bernstein and U. Vazirani, "Quantum complexity theory", SIAM Journal on
Computing 26 (1997), 1411-1473 (BQP ⊆ PSPACE); S. Arora and B. Barak,
Computational Complexity: A Modern Approach, 2009, Theorem 10.2.
-/

namespace MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPSPACE

open Cslib.Complexity.Classes
open MetaMathlibExt.ComplexityTheory
open Cslib.Complexity Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.BitstringEncoding
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst)
open MetaMathlibExt.TM2Composition (eval_mono)

/-! ### Folds in polynomial time -/

section Fold

variable {α γ δ : Type} [BitstringEncoding α] [BitstringEncoding γ] [BitstringEncoding δ]

-- A fold is polynomial-time when some measure `Φ` of the accumulator bounds its length and grows
-- at each step by at most the length that the list entry takes in the encoding of the list.
private theorem polyRaw_foldl {f : γ × α → γ} (hf : PolyRaw f) (Φ : γ → ℕ) (A B : ℕ)
    (h₁ : ∀ c, (bitEncode c).length ≤ A * Φ c + B) (h₂ : ∀ c, Φ c ≤ (bitEncode c).length)
    (h₃ : ∀ c a, Φ (f (c, a)) ≤ Φ c + (2 * (bitEncode a).length + 1)) :
    PolyRaw fun p : γ × List α => p.2.foldl (fun c a => f (c, a)) p.1 := by
  have h (l : List α) (c : γ) :
      Φ (l.foldl (fun c a => f (c, a)) c) ≤ Φ c + (bitEncode l).length := by
    induction l generalizing c with
    | nil => simp
    | cons a l ih =>
      have := h₃ c a
      have := ih (f (c, a))
      rw [List.foldl_cons, PolyRaw.encode_cons, List.length_append, length_delimit]
      omega
  refine .foldl hf (.C A * .X + .C B) fun c l => (h₁ _).trans ?_
  have := h l c
  have := h₂ c
  simp only [PolyRaw.encode_pair, List.length_append, length_delimit, Polynomial.eval_add,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  gcongr
  omega

private theorem polyRaw_reverse : PolyRaw fun l : List α => l.reverse :=
  ((PolyRaw.pair (.const []) .id).comp (polyRaw_foldl (f := fun p : List α × α => p.2 :: p.1)
    (.cons .snd .fst) (fun l => (bitEncode l).length) 1 0 (by simp) (fun _ => le_rfl) fun l a => by
      simp only [PolyRaw.encode_cons, List.length_append, length_delimit]
      omega)).congr fun l => by simp

private theorem size_mul_le (a b : ℕ) : (a * b).size ≤ a.size + b.size :=
  Nat.size_le.mpr (pow_add 2 _ _ ▸ Nat.mul_lt_mul'' a.lt_size_self b.lt_size_self)

private theorem size_add_le (a b : ℕ) : (a + b).size ≤ a.size + b.size := by
  rcases a.eq_zero_or_pos with rfl | ha
  · simp
  rcases b.eq_zero_or_pos with rfl | hb
  · simp
  have hx : 2 ^ 1 ≤ 2 ^ a.size := Nat.pow_le_pow_right two_pos (Nat.size_pos.mpr ha)
  have hy : 2 ^ 1 ≤ 2 ^ b.size := Nat.pow_le_pow_right two_pos (Nat.size_pos.mpr hb)
  have := a.lt_size_self
  have := b.lt_size_self
  rw [Nat.size_le, pow_add]
  nlinarith

-- Horner's scheme, for products, powers of two and binary expansions.
private theorem polyRaw_horner {h : α → List δ} {f g : α → δ → ℕ} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) (hg : PolyRaw fun p : α × δ => g p.1 p.2) (n : ℕ) :
    PolyRaw fun a => (h a).foldl (fun c d => c * f a d + g a d) n := by
  have h₁ : PolyRaw fun p : ℕ × ℕ × ℕ => p.1 * p.2.1 + p.2.2 :=
    .natAdd (.natMul .fst .snd_fst) .snd_snd
  refine ((PolyRaw.pair (.const n) (.listMap (f := fun a d => (f a d, g a d)) hh
    (.pair hf hg))).comp (polyRaw_foldl h₁ Nat.size 1 0 (fun c => ?_) (fun c => ?_)
      fun c p => ?_)).congr fun a => by simp [List.foldl_map]
  · rw [BinaryNatEncoding.length_bitEncode]; omega
  · rw [BinaryNatEncoding.length_bitEncode]
  · have := size_add_le (c * p.1) p.2
    have := size_mul_le c p.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, BinaryNatEncoding.length_bitEncode]
    dsimp only
    omega

private theorem polyRaw_prod {h : α → List δ} {f : α → δ → ℕ} (hh : PolyRaw h)
    (hf : PolyRaw fun p : α × δ => f p.1 p.2) : PolyRaw fun a => ((h a).map (f a)).prod :=
  (polyRaw_horner (g := fun _ _ => 0) hh hf (.const 0) 1).congr fun a => by
    simp [List.prod_eq_foldl, List.foldl_map]

private theorem polyRaw_two_pow {n : α → ℕ} (hn : PolyRaw n) (q : Polynomial ℕ)
    (hq : ∀ a, n a ≤ q.eval (bitEncode a).length) : PolyRaw fun a => 2 ^ n a :=
  (polyRaw_prod (f := fun _ _ => 2) (.range hn q hq) (.const 2)).congr fun a => by simp

private theorem polyRaw_qNumOf : PolyRaw qNumOf :=
  (polyRaw_horner (f := fun _ _ => 2) (g := fun _ b => if b then 1 else 0) polyRaw_reverse
    (.const 2) (.ite .snd (.const 1) (.const 0)) 0).congr fun x => by
      induction x with
      | nil => rfl
      | cons b x ih =>
        rw [List.reverse_cons, List.foldl_append, ih, qNumOf]
        simp [mul_comm, add_comm]

private theorem polyRaw_mod {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => f a % g a :=
  .comp (.pair hf hg) BinaryNatArith.natMod_raw

private theorem polyRaw_getD (d : α) : PolyRaw fun p : List α × ℕ => p.1.getD p.2 d := by
  obtain ⟨F, hF, hFe⟩ := PolyRaw.dropTakeOne (β := α)
  refine ⟨_, polyIte (hF.comp polyIsEmpty) (polyConst (bitEncode d)) (hF.comp polyFirstFrame),
    fun p => ?_⟩
  simp only [Function.comp_apply, hFe, List.take_one, List.head?_drop, List.getD_eq_getElem?_getD]
  cases p.1[p.2]? with
  | none => rfl
  | some a =>
    have : (delimit (bitEncode a)).isEmpty = false := by
      rw [List.isEmpty_eq_false_iff, ne_eq, ← List.length_eq_zero_iff, length_delimit]
      omega
    have h := firstFrame_delimit (bitEncode a) []
    rw [List.append_nil] at h
    simp [PolyRaw.encode_cons, PolyRaw.encode_nil, this, h]

end Fold

/-! ### Gaussian integers as pairs of differences -/

-- The Gaussian integer `(a - b) + (c - d) i` as `((a, b), c, d)`.
private abbrev Gauss := (ℕ × ℕ) × ℕ × ℕ

private def val (z : Gauss) : ℂ := ⟨z.1.1 - z.1.2, z.2.1 - z.2.2⟩

private def mul (z w : Gauss) : Gauss :=
  ((z.1.1 * w.1.1 + z.1.2 * w.1.2 + (z.2.1 * w.2.2 + z.2.2 * w.2.1),
    z.1.1 * w.1.2 + z.1.2 * w.1.1 + (z.2.1 * w.2.1 + z.2.2 * w.2.2)),
    z.1.1 * w.2.1 + z.1.2 * w.2.2 + (z.2.1 * w.1.1 + z.2.2 * w.1.2),
    z.1.1 * w.2.2 + z.1.2 * w.2.1 + (z.2.1 * w.1.2 + z.2.2 * w.1.1))

private theorem val_mul (z w : Gauss) : val (mul z w) = val z * val w := by
  apply Complex.ext <;> simp [val, mul] <;> ring

-- The real part of the product of `z` and the conjugate of `w`.
private def dot (z w : Gauss) : ℕ × ℕ :=
  (z.1.1 * w.1.1 + z.1.2 * w.1.2 + (z.2.1 * w.2.1 + z.2.2 * w.2.2),
    z.1.1 * w.1.2 + z.1.2 * w.1.1 + (z.2.1 * w.2.2 + z.2.2 * w.2.1))

private theorem dot_sub (z w : Gauss) :
    ((dot z w).1 - (dot z w).2 : ℝ) = (val z * starRingEnd ℂ (val w)).re := by
  simp [val, dot]
  ring

-- The sum of the four parts, which bounds the length of a product.
private def total (z : Gauss) : ℕ := z.1.1 + z.1.2 + (z.2.1 + z.2.2)

private theorem total_mul (z w : Gauss) : total (mul z w) = total z * total w := by
  simp only [total, mul]
  ring

private theorem length_gauss (z : Gauss) : (bitEncode z).length =
    4 * z.1.1.size + 2 * z.1.2.size + 2 * z.2.1.size + z.2.2.size + 4 := by
  simp only [PolyRaw.encode_prod, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  ring

private theorem size_total_le (z : Gauss) : (total z).size ≤ (bitEncode z).length := by
  have := size_add_le (z.1.1 + z.1.2) (z.2.1 + z.2.2)
  have := size_add_le z.1.1 z.1.2
  have := size_add_le z.2.1 z.2.2
  rw [length_gauss, total]
  omega

section PolyTime

variable {α : Type} [BitstringEncoding α]

private theorem polyRaw_parts {f : α → Gauss} (hf : PolyRaw f) :
    (PolyRaw fun a => (f a).1.1) ∧ (PolyRaw fun a => (f a).1.2) ∧ (PolyRaw fun a => (f a).2.1) ∧
      PolyRaw fun a => (f a).2.2 :=
  ⟨(hf.comp .fst).comp .fst, (hf.comp .fst).comp .snd, (hf.comp .snd).comp .fst,
    (hf.comp .snd).comp .snd⟩

private theorem polyRaw_mul {f g : α → Gauss} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => mul (f a) (g a) := by
  obtain ⟨a, b, c, d⟩ := polyRaw_parts hf
  obtain ⟨a', b', c', d'⟩ := polyRaw_parts hg
  exact .pair
    (.pair (.natAdd (.natAdd (.natMul a a') (.natMul b b')) (.natAdd (.natMul c d') (.natMul d c')))
      (.natAdd (.natAdd (.natMul a b') (.natMul b a')) (.natAdd (.natMul c c') (.natMul d d'))))
    (.pair (.natAdd (.natAdd (.natMul a c') (.natMul b d')) (.natAdd (.natMul c a') (.natMul d b')))
      (.natAdd (.natAdd (.natMul a d') (.natMul b c')) (.natAdd (.natMul c b') (.natMul d a'))))

private theorem polyRaw_dot {f g : α → Gauss} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => dot (f a) (g a) := by
  obtain ⟨a, b, c, d⟩ := polyRaw_parts hf
  obtain ⟨a', b', c', d'⟩ := polyRaw_parts hg
  exact .pair
    (.natAdd (.natAdd (.natMul a a') (.natMul b b')) (.natAdd (.natMul c c') (.natMul d d')))
    (.natAdd (.natAdd (.natMul a b') (.natMul b a')) (.natAdd (.natMul c d') (.natMul d c')))

end PolyTime

/-! ### Gates as rows of Gaussian integers -/

-- The rational number `e` times the multiple `D` of its denominator.
private def scaled (D : ℕ) (e : RatEnc) : ℕ × ℕ :=
  if e.1 then (0, e.2.1 * (D / e.2.2)) else (e.2.1 * (D / e.2.2), 0)

private theorem scaled_sub {D : ℕ} {e : RatEnc} (h : e.2.2 = 0 ∨ e.2.2 ∣ D) :
    ((scaled D e).1 - (scaled D e).2 : ℝ) = D * (toRat e : ℝ) := by
  obtain ⟨b, n, q⟩ := e
  have key : ((n * (D / q) : ℕ) : ℝ) = D * (n / q) := by
    rcases h with rfl | h
    · simp
    · rw [Nat.cast_mul, Nat.cast_div_charZero h]
      ring
  cases b <;> simp only [scaled, toRat, Bool.false_eq_true, ite_true, ite_false, key] <;>
    push_cast <;> ring

-- The place values of the two qubits of the gate `g` on `N` qubits, the number of basis states and
-- the entries of the matrix of `g` times their common denominator. The minimum only matters for
-- gates that are not well-formed.
private abbrev Row := (ℕ × ℕ × ℕ) × List Gauss

private def row (N : ℕ) (g : QGate) : Row :=
  ((2 ^ min N g.1, 2 ^ min N g.2.1, 2 ^ N),
    g.2.2.map fun e => (scaled (gateDenom g) e.1, scaled (gateDenom g) e.2))

-- The basis state and the entry that a path meets when it chooses the column `c` in the row of `s`.
private def move (r : Row) (s c : ℕ) : ℕ :=
  (s - s / r.1.1 % 2 * r.1.1 - s / r.1.2.1 % 2 * r.1.2.1 + c / 2 * r.1.1 + c % 2 * r.1.2.1) %
    r.1.2.2

private def entry (r : Row) (s c : ℕ) : Gauss :=
  r.2.getD ((s / r.1.1 % 2 * 2 + s / r.1.2.1 % 2) * 4 + c) 0

section Row

variable {N : ℕ} {g : QGate} (hi : g.1 < N) (hj : g.2.1 < N) (s : ℕ) (b : Fin 2 × Fin 2)
include hi hj

private theorem move_row : move (row N g) s (b.1 * 2 + b.2) = setBits N s g.1 g.2.1 b := by
  have h₁ : (b.1 * 2 + b.2 : ℕ) / 2 = b.1 := by omega
  have h₂ : (b.1 * 2 + b.2 : ℕ) % 2 = b.2 := by omega
  simp only [move, row, min_eq_right hi.le, min_eq_right hj.le, h₁, h₂]
  rfl

private theorem val_entry_row : val (entry (row N g) s (b.1 * 2 + b.2)) =
    gateDenom g * matrixOfEntries g.2.2 (qBit g.1 s, qBit g.2.1 s) b := by
  have hdvd {e : RatEnc} (h : ratDenom e ∣ gateDenom g) : e.2.2 = 0 ∨ e.2.2 ∣ gateDenom g := by
    refine or_iff_not_imp_left.mpr fun h₀ => ?_
    rwa [ratDenom, max_eq_left (Nat.one_le_iff_ne_zero.mpr h₀)] at h
  simp only [entry, row, min_eq_right hi.le, min_eq_right hj.le, matrixOfEntries, qIdx2, qBit,
    List.getD_eq_getElem?_getD, List.getElem?_map]
  cases h : g.2.2[(s / 2 ^ g.1 % 2 * 2 + s / 2 ^ g.2.1 % 2) * 4 + (b.1 * 2 + b.2 : ℕ)]? with
  | none =>
    simp only [Option.map_none, Option.getD_none]
    apply Complex.ext <;> simp [val, toComplex, toRat]
  | some e =>
    have hD : ratDenom e.1 * ratDenom e.2 ∣ gateDenom g :=
      List.dvd_prod (List.mem_map_of_mem (List.mem_of_getElem? h))
    simp only [Option.map_some, Option.getD_some]
    apply Complex.ext
    · simpa [val, toComplex] using scaled_sub (hdvd (dvd_of_mul_right_dvd hD))
    · simpa [val, toComplex] using scaled_sub (hdvd (dvd_of_mul_left_dvd hD))

end Row

private theorem polyRaw_scaled {α : Type} [BitstringEncoding α] {D : α → ℕ} {e : α → RatEnc}
    (hD : PolyRaw D) (he : PolyRaw e) : PolyRaw fun a => scaled (D a) (e a) :=
  have h := PolyRaw.natMul (he.comp .snd_fst) (.natDiv hD (he.comp .snd_snd))
  .ite (he.comp .fst) (.pair (.const 0) h) (.pair h (.const 0))

private theorem polyRaw_gateDenom : PolyRaw gateDenom :=
  have h {f : RatEnc × RatEnc → RatEnc} (hf : PolyRaw f) :
      PolyRaw fun p : QGate × (RatEnc × RatEnc) => ratDenom (f p.2) :=
    (PolyRaw.natAdd (.const 1) (.natSub ((PolyRaw.snd.comp hf).comp .snd_snd) (.const 1))).congr
      fun p => by unfold ratDenom; omega
  (polyRaw_prod (h := fun g : QGate => g.2.2) (f := fun _ p => ratDenom p.1 * ratDenom p.2) .snd_snd
    (.natMul (h .fst) (h .snd))).congr fun _ => rfl

private theorem polyRaw_row {N : List Bool → ℕ} (hN : PolyRaw N) {q : Polynomial ℕ}
    (hq : ∀ x, N x ≤ q.eval x.length) :
    PolyRaw fun p : List Bool × QGate => row (N p.1) p.2 := by
  have hn : PolyRaw fun p : List Bool × QGate => N p.1 := PolyRaw.fst.comp hN
  have hq' (p : List Bool × QGate) : N p.1 ≤ q.eval (bitEncode p).length :=
    (hq p.1).trans (eval_mono q (by
      rw [PolyRaw.encode_prod, List.length_append, length_delimit, length_bitEncode_bits]; omega))
  have h {f : QGate → ℕ} (hf : PolyRaw f) :
      PolyRaw fun p : List Bool × QGate => 2 ^ min (N p.1) (f p.2) :=
    polyRaw_two_pow ((PolyRaw.natSub hn (.natSub hn (PolyRaw.snd.comp hf))).congr
      fun p => Nat.sub_sub_eq_min _ _) q fun p => (min_le_left _ _).trans (hq' p)
  have hD : PolyRaw fun p : (List Bool × QGate) × (RatEnc × RatEnc) => gateDenom p.1.2 :=
    (PolyRaw.fst.comp .snd).comp polyRaw_gateDenom
  exact .pair (.pair (h .fst) (.pair (h .snd_fst) (polyRaw_two_pow hn q hq')))
    (.listMap (f := fun p e => (scaled (gateDenom p.2) e.1, scaled (gateDenom p.2) e.2))
      (PolyRaw.snd.comp .snd_snd) (.pair (polyRaw_scaled hD (PolyRaw.snd.comp .fst))
        (polyRaw_scaled hD (PolyRaw.snd.comp .snd))))

/-! ### Paths through a circuit -/

-- The basis state reached, the columns still to be chosen, as digits in base `4`, and the product
-- of the entries met.
private abbrev Path := (ℕ × ℕ) × Gauss

-- A path goes through one more gate.
private def follow (p : Path × Row) : Path :=
  ((move p.2 p.1.1.1 (p.1.1.2 % 4), p.1.1.2 / 4), mul p.1.2 (entry p.2 p.1.1.1 (p.1.1.2 % 4)))

private theorem polyRaw_follow : PolyRaw follow := by
  have hs : PolyRaw fun p : Path × Row => p.1.1.1 := (PolyRaw.fst.comp .fst).comp .fst
  have hb : PolyRaw fun p : Path × Row => p.1.1.2 := (PolyRaw.fst.comp .fst).comp .snd
  have hz : PolyRaw fun p : Path × Row => p.1.2 := PolyRaw.fst.comp .snd
  have hA : PolyRaw fun p : Path × Row => p.2.1.1 := (PolyRaw.snd.comp .fst).comp .fst
  have hB : PolyRaw fun p : Path × Row => p.2.1.2.1 := (PolyRaw.snd.comp .fst).comp .snd_fst
  have hC : PolyRaw fun p : Path × Row => p.2.1.2.2 := (PolyRaw.snd.comp .fst).comp .snd_snd
  have hE : PolyRaw fun p : Path × Row => p.2.2 := PolyRaw.snd.comp .snd
  have hc := polyRaw_mod hb (.const 4)
  have hi := polyRaw_mod (.natDiv hs hA) (.const 2)
  have hj := polyRaw_mod (.natDiv hs hB) (.const 2)
  exact .pair (.pair (polyRaw_mod (.natAdd (.natAdd (.natSub (.natSub hs (.natMul hi hA))
    (.natMul hj hB)) (.natMul (.natDiv hc (.const 2)) hA))
      (.natMul (polyRaw_mod hc (.const 2)) hB)) hC) (.natDiv hb (.const 4)))
    (polyRaw_mul hz (.comp (.pair hE (.natAdd (.natMul (.natAdd (.natMul hi (.const 2)) hj)
      (.const 4)) hc)) (polyRaw_getD 0)))

private theorem polyRaw_foldl_follow : PolyRaw fun p : Path × List Row =>
    p.2.foldl (fun c a => follow (c, a)) p.1 := by
  refine polyRaw_foldl polyRaw_follow (fun p => p.1.1.size + p.1.2.size + (total p.2).size) 9 7
    (fun p => ?_) (fun p => ?_) fun p r => ?_
  · have h₁ : p.2.1.1.size ≤ (total p.2).size := Nat.size_le_size (by unfold total; omega)
    have h₂ : p.2.1.2.size ≤ (total p.2).size := Nat.size_le_size (by unfold total; omega)
    have h₃ : p.2.2.1.size ≤ (total p.2).size := Nat.size_le_size (by unfold total; omega)
    have h₄ : p.2.2.2.size ≤ (total p.2).size := Nat.size_le_size (by unfold total; omega)
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod, List.length_append, length_delimit,
      List.length_append, length_delimit, length_gauss, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  · have := size_total_le p.2
    rw [PolyRaw.encode_prod, PolyRaw.encode_prod, List.length_append, length_delimit,
      List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      BinaryNatEncoding.length_bitEncode]
    omega
  · obtain ⟨⟨s, b⟩, z⟩ := p
    obtain ⟨⟨A, B, C⟩, E⟩ := r
    have hE : (total (entry ((A, B, C), E) s (b % 4))).size ≤ (bitEncode E).length := by
      rw [entry, List.getD_eq_getElem?_getD]
      cases h : E[(s / A % 2 * 2 + s / B % 2) * 4 + b % 4]? with
      | none => exact Nat.zero_le _
      | some w =>
        refine (size_total_le w).trans ?_
        rw [PolyRaw.encode_list, List.length_flatten, List.map_map, List.map_map]
        refine le_trans ?_ (List.le_sum_of_mem (List.mem_map_of_mem (List.mem_of_getElem? h)))
        simp only [Function.comp_apply, length_delimit]
        omega
    have hs : (move ((A, B, C), E) s (b % 4)).size ≤ s.size + (A.size + B.size) := by
      refine (Nat.size_le_size (show _ ≤ s + (A + B) from (Nat.mod_le _ _).trans ?_)).trans
        ((size_add_le _ _).trans (Nat.add_le_add_left (size_add_le _ _) _))
      have h₁ : b % 4 / 2 * A ≤ 1 * A := Nat.mul_le_mul_right _ (by omega)
      have h₂ : b % 4 % 2 * B ≤ 1 * B := Nat.mul_le_mul_right _ (by omega)
      dsimp only
      omega
    have : (b / 4).size ≤ b.size := Nat.size_le_size (Nat.div_le_self _ _)
    have := size_mul_le (total z) (total (entry ((A, B, C), E) s (b % 4)))
    simp only [follow, total_mul, PolyRaw.encode_pair, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode]
    omega

-- The path from the basis state `s` through the gates `l`, last gate first, whose columns are the
-- digits of `b` in base `4`. The factor `z` multiplies its weight.
private def run (N : ℕ) (l : List QGate) (s b : ℕ) (z : Gauss) : Path :=
  (l.reverse.map (row N)).foldl (fun c r => follow (c, r)) ((s, b), z)

-- The weight of a path that should end in the basis state `t`.
private def final (t : ℕ) (p : Path) : Gauss := if decide (p.1.1 = t) then p.2 else 0

private theorem polyRaw_final {N : List Bool → ℕ} (hN : PolyRaw N) {q : Polynomial ℕ}
    (hq : ∀ x, N x ≤ q.eval x.length) {gates : List Bool → List QGate} (hg : PolyRaw gates)
    {f : List Bool × ℕ → ℕ × ℕ} (hf : PolyRaw f) {z : List Bool × ℕ → Gauss} (hz : PolyRaw z) :
    PolyRaw fun p : List Bool × ℕ =>
      final (qNumOf p.1) (run (N p.1) (gates p.1) (f p).1 (f p).2 (z p)) := by
  have h : PolyRaw fun p : List Bool × ℕ => run (N p.1) (gates p.1) (f p).1 (f p).2 (z p) :=
    (PolyRaw.pair (.pair hf hz) (PolyRaw.fst.comp (.listMap (f := fun x g => row (N x) g)
      (hg.comp polyRaw_reverse) (polyRaw_row hN hq)))).comp polyRaw_foldl_follow
  exact .ite (.comp (.pair ((h.comp .fst).comp .fst) (PolyRaw.fst.comp polyRaw_qNumOf)) .natEq)
    (h.comp .snd) (.const 0)

/-! ### The sum over all paths -/

-- A sum over the numbers with a last digit below `m`.
private theorem sum_range_digit {E : Type*} [AddCommMonoid E] (F : ℕ → ℕ → E) (m k : ℕ) :
    ∑ i ∈ Finset.range (m * k), F (i % m) (i / m) =
      ∑ j ∈ Finset.range k, ∑ d ∈ Finset.range m, F d j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, Finset.sum_range_succ]
    refine congrArg _ (Finset.sum_congr rfl fun d hd => ?_)
    have hd := Finset.mem_range.mp hd
    rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hd, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hd,
      Nat.add_zero]

-- The weights of the paths from `s` add up to the amplitude of `s` after the circuit `l`, times the
-- denominators.
private theorem sum_final {N t : ℕ} (l : List QGate) (hl : ∀ g ∈ l, g.1 < N ∧ g.2.1 < N)
    (s : Fin (2 ^ N)) (z : Gauss) :
    ∑ b ∈ Finset.range (4 ^ l.length), val (final t (run N l s b z)) =
      val z * (l.map gateDenom).prod *
        applyCircuit N l (fun s => if s.val = t then 1 else 0) s := by
  induction l using List.reverseRecOn generalizing s z with
  | nil =>
    by_cases h : s.val = t <;> simp [run, final, applyCircuit, h, val, Complex.ext_iff]
  | append_singleton l g ih =>
    have hg := hl g (by simp)
    have hrun (b : ℕ) : run N (l ++ [g]) s b z = run N l (move (row N g) s (b % 4)) (b / 4)
        (mul z (entry (row N g) s (b % 4))) := by
      simp [run, follow]
    have hdigit (F : ℕ → ℂ) :
        ∑ c ∈ Finset.range 4, F c = ∑ b : Fin 2 × Fin 2, F (b.1 * 2 + b.2) := by
      simp [Finset.sum_range_succ, Fintype.sum_prod_type, Fin.sum_univ_two, add_assoc]
    have hb (b : Fin 2 × Fin 2) := ih (fun g h => hl g (by simp [h]))
      (setBits N s g.1 g.2.1 b) (mul z (entry (row N g) s (b.1 * 2 + b.2)))
    simp only [hrun]
    rw [List.length_append, List.length_singleton, pow_succ', sum_range_digit (fun c b =>
      val (final t (run N l (move (row N g) s c) b (mul z (entry (row N g) s c))))),
      Finset.sum_comm, hdigit, applyCircuit_append]
    simp only [move_row hg.1 hg.2, hb, val_mul, val_entry_row hg.1 hg.2]
    simp only [applyCircuit, List.foldl_cons, List.foldl_nil, applyGate, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp
    ring

-- The two parts of the weight of a pair of paths from one basis state, with a sign for the output
-- qubit. The digits of `i` are the basis state and the two lists of columns.
private def weight (N t : ℕ) (l : List QGate) (i : ℕ) : ℕ × ℕ :=
  dot (final t (run N l (i % 2 ^ N) (i / 2 ^ N % 4 ^ l.length)
      ((i % 2 ^ N % 2, 1 - i % 2 ^ N % 2), 0, 0)))
    (final t (run N l (i % 2 ^ N) (i / 2 ^ N / 4 ^ l.length) ((1, 0), 0, 0)))

private theorem sum_weight {N t : ℕ} (l : List QGate) (hl : ∀ g ∈ l, g.1 < N ∧ g.2.1 < N) :
    ∑ i ∈ Finset.range (2 ^ N * (4 ^ l.length * 4 ^ l.length)),
        ((weight N t l i).1 - (weight N t l i).2 : ℝ) =
      (l.map gateDenom).prod ^ 2 *
        (2 * acceptProb (applyCircuit N l fun s => if s.val = t then 1 else 0) -
          sqNorm (applyCircuit N l fun s => if s.val = t then 1 else 0)) := by
  simp only [weight, dot_sub]
  rw [sum_range_digit (fun s b => (val (final t (run N l s (b % 4 ^ l.length)
      ((s % 2, 1 - s % 2), 0, 0))) * starRingEnd ℂ (val (final t (run N l s (b / 4 ^ l.length)
        ((1, 0), 0, 0))))).re), Finset.sum_comm, Finset.sum_range, acceptProb, sqNorm,
    Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [sum_range_digit (fun b c => (val (final t (run N l s b ((s % 2, 1 - s % 2), 0, 0))) *
      starRingEnd ℂ (val (final t (run N l s c ((1, 0), 0, 0))))).re)]
  simp only [← Complex.re_sum, ← Finset.sum_mul, ← Finset.mul_sum, ← map_sum, sum_final l hl s]
  generalize applyCircuit N l (fun s => if s.val = t then 1 else 0) s = ψ
  generalize (l.map gateDenom).prod = P
  have hq : qBit 0 s = ⟨s % 2, Nat.mod_lt _ two_pos⟩ := Fin.ext (by simp [qBit])
  have h₁ : val ((1, 0), 0, 0) = 1 := by apply Complex.ext <;> simp [val]
  rcases Nat.mod_two_eq_zero_or_one s with h | h
  · have h₂ : val ((0, 1), 0, 0) = -1 := by apply Complex.ext <;> simp [val]
    simp [hq, h, h₁, h₂]
    ring
  · simp [hq, h, h₁]
    ring

private theorem bqpInitState_eq (x : List Bool) (a : ℕ) :
    bqpInitState x a = fun s => if s.val = qNumOf x then 1 else 0 := by
  have hx : qNumOf x < 2 ^ x.length := qNumOf_lt_two_pow_add x 0
  funext s
  simp only [bqpInitState, tensorProd, basisState, zeroState, mul_ite, mul_one, mul_zero, ← ite_and,
    Nat.div_eq_zero_iff_lt (Nat.two_pow_pos x.length)]
  refine if_congr ⟨fun ⟨h₁, h₂⟩ => ?_, fun h => ?_⟩ rfl rfl
  · rwa [Nat.mod_eq_of_lt h₁] at h₂
  · rw [h]
    exact ⟨hx, Nat.mod_eq_of_lt hx⟩

/-- **BQP is contained in PSPACE.** Every decision problem in BQP, the class of bounded-error
quantum polynomial-time decision problems, lies in PSPACE, the class of decision problems
decidable in polynomial space.

Source: E. Bernstein and U. Vazirani, "Quantum
complexity theory", SIAM Journal on Computing 26 (1997), 1411-1473
(BQP ⊆ PSPACE); S. Arora and B. Barak, Computational Complexity: A Modern
Approach, 2009, Theorem 10.2. -/
public theorem bqp_subset_pspace :
    BQP ⊆ PSPACE := by
  rintro L ⟨a, -, gates, hg, -, hwf, hL⟩
  let N (x : List Bool) : ℕ := x.length + a.eval x.length
  have hN : PolyRaw N := .natAdd .length (.polyEval a .length)
  have hq (x : List Bool) : N x ≤ (.X + a : Polynomial ℕ).eval x.length := by simp [N]
  have hg : PolyRaw gates := .of_bits hg
  have hC : PolyRaw fun x => 2 ^ N x := polyRaw_two_pow hN _ fun x =>
    (hq x).trans (eval_mono _ (PolyRaw.length_le_encode_list x))
  have hM : PolyRaw fun x => 4 ^ (gates x).length :=
    (polyRaw_prod (f := fun _ _ => 4) hg (.const 4)).congr fun x => by simp
  have hs := polyRaw_mod .snd (PolyRaw.fst.comp hC)
  have hb := PolyRaw.natDiv .snd (PolyRaw.fst.comp hC)
  have hw : PolyRaw fun p : List Bool × ℕ => weight (N p.1) (qNumOf p.1) (gates p.1) p.2 :=
    polyRaw_dot
      (polyRaw_final hN hq hg (.pair hs (polyRaw_mod hb (PolyRaw.fst.comp hM)))
        (.pair (.pair (polyRaw_mod hs (.const 2)) (.natSub (.const 1) (polyRaw_mod hs (.const 2))))
          (.const (0, 0))))
      (polyRaw_final hN hq hg (.pair hs (.natDiv hb (PolyRaw.fst.comp hM)))
        (.const ((1, 0), 0, 0)))
  refine PolynomialSpaceSum.mem_PSPACE_of_sum_lt_sum
    (K := fun x => 2 ^ N x * (4 ^ (gates x).length * 4 ^ (gates x).length))
    (.natMul hC (.natMul hM hM)) (hw.comp .fst) (hw.comp .snd) fun x => ?_
  have h := sum_weight (N := N x) (t := qNumOf x) (gates x) fun g hg =>
    ⟨(hwf x g hg).1.trans (hwf x g hg).2.1, (hwf x g hg).2.1⟩
  rw [← bqpInitState_eq, sqNorm_applyCircuit (hwf x), sqNorm_bqpInitState,
    Finset.sum_sub_distrib] at h
  have hP : (0 : ℝ) < ((gates x).map gateDenom).prod ^ 2 := by
    refine pow_pos (Nat.cast_pos.mpr (List.prod_pos fun n hn => ?_)) 2
    obtain ⟨g, -, rfl⟩ := List.mem_map.mp hn
    exact gateDenom_pos g
  rw [← Nat.cast_lt (α := ℝ), Nat.cast_sum, Nat.cast_sum, ← sub_pos, h, mul_pos_iff_of_pos_left hP]
  refine ⟨fun hx => by linarith [(hL x).1 hx], fun hx => ?_⟩
  by_contra hx'
  linarith [(hL x).2 (Bool.eq_false_iff.mpr hx')]

end MetaMathlibExt.Complexity.KeyTheorems.BQPSubsetPSPACE
