/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Chain
public import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Conic
import CSLibExt.Complexity.NPComplete.BinaryQuadraticDiophantine.Shorten
import CSLibExt.Complexity.NPComplete.EdgeMatchingPuzzle
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.FramedCNF.Normalize
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw

/-!
# The certificate and its binary length

Each row has seven signed fields. Their bit lengths and the number of intermediate rows may
vary. The two nonnegative coordinates can witness a small solution directly, in which case
the remaining fields need not be used.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding

/-- Seven signed integers, each represented by a pair of naturals. -/
abbrev Block := BinaryQuadraticDiophantineInstance × (ℕ × ℕ)

/-- Read the modulus, two residues, norm, denominator and two multiplier coordinates. -/
def row (w : Block) : Row :=
  ⟨intOf w.1.1, intOf w.1.2.1, intOf w.1.2.2.1, intOf w.1.2.2.2.1,
    intOf w.1.2.2.2.2.1, intOf w.1.2.2.2.2.2, intOf w.2⟩

/-- Two direct coordinates, height and orientation, and the first, last and interior rows. -/
abbrev Certificate := ℕ × ℕ × ℕ × (ℕ × ℕ) × Block × Block × List Block

/-- Checks for the compressed form of a witness in either order of the variables. -/
def Compressed (p : Form) (H : ℕ) (t : ℤ) (s e : Row) (xs : List Row) : Prop :=
  p.Height H ∧ p.End t e.u e.r ∧ e.m = p.M ∧ e.n = p.N ∧
    Start (H ^ 8) p.D s ∧ Path (H ^ 8) p.D s xs e

/-- Accept a direct witness or one of the two orientations of the compressed witness. -/
def Accept (i : BinaryQuadraticDiophantineInstance) (w : Certificate) : Prop :=
  let check := fun p => Compressed p w.2.2.1 (intOf w.2.2.2.1) (row w.2.2.2.2.1)
    (row w.2.2.2.2.2.1) (w.2.2.2.2.2.2.map row)
  eval i w.1 w.2.1 = 0 ∨ check (form i) ∨ check (form i).swap

private theorem compressed_sound {p : Form} {H : ℕ} {t : ℤ} {s e : Row} {xs : List Row}
    (hc : Compressed p H t s e xs) : ∃ x y : ℕ, p.apply x y = 0 := by
  obtain ⟨hp, hend, hm, hn, hs, hpath⟩ := hc
  have hb : 100 ≤ H ^ 8 := hp.1.trans (le_self_pow₀ (by have := hp.1; omega) (by decide))
  obtain ⟨v, hv, en, hl⟩ := lift_path hend.2.2.1 hb hs hpath
  rw [hm] at hv
  exact Form.recover hp (en.trans hn) hl (Form.transfer (v := e.rep p.D) hend hv)

/-- Acceptance implies feasibility even for arbitrarily long certificates. -/
theorem sound {i : BinaryQuadraticDiophantineInstance} {w : Certificate} (hw : Accept i w) :
    BinaryQuadraticDiophantineFeasible i := by
  rcases hw with h | h | h
  · exact ⟨w.1, w.2.1, h⟩
  · exact compressed_sound h
  · obtain ⟨x, y, e⟩ := compressed_sound h
    refine ⟨y, x, ?_⟩
    change (form i).apply y x = 0
    rw [← e]
    unfold Form.apply Form.swap
    dsimp
    ring

/-- Bit budget for a cubic number of bits in the raw input length. -/
noncomputable def budget : Polynomial ℕ :=
  Polynomial.C 100000000 * (Polynomial.X + Polynomial.C 10) ^ 3

private theorem height_of_decode {x : List Bool} {i : BinaryQuadraticDiophantineInstance}
    (hi : bitDecode x = some i) : (form i).Height (2 ^ (x.length + 8)) := by
  have small {s : List Bool} {u : ℕ} (hs : bitDecode s = some u) (hl : s.length ≤ x.length) :
      u ≤ 2 ^ (x.length + 8) := by
    have hd : Computability.decodeNat s = u := Option.some.inj hs
    have hn := Cslib.Complexity.FramedCNF.length_normalizeNat_le s
    rw [Cslib.Complexity.FramedCNF.normalizeNat_eq_encode_decode, hd,
      BinaryNatEncoding.length_encodeNat] at hn
    exact (Nat.size_le.mp (show u.size ≤ x.length + 8 by omega)).le
  have small' {s : List Bool} {a : ℕ × ℕ} (hs : bitDecode s = some a) (hl : s.length ≤ x.length) :
      |intOf a| ≤ ((2 ^ (x.length + 8) : ℕ) : ℤ) := by
    obtain ⟨u, v, rfl, hu, hv⟩ := decoded_pair_parts hs
    simp only [List.length_append, length_delimit] at hl
    have := small hu (by omega)
    have := small hv (by omega)
    rw [intOf, abs_le]
    omega
  have h : (100 : ℕ) ≤ 2 ^ (x.length + 8) := by
    exact le_trans (by decide : 100 ≤ 2 ^ 8) (Nat.pow_le_pow_right (by decide) (by omega))
  obtain ⟨a, s₁, rfl, ha, hs₁⟩ := decoded_pair_parts hi
  obtain ⟨b, s₂, rfl, hb, hs₂⟩ := decoded_pair_parts hs₁
  obtain ⟨c, s₃, rfl, hc, hs₃⟩ := decoded_pair_parts hs₂
  obtain ⟨d, s₄, rfl, hd, hs₄⟩ := decoded_pair_parts hs₃
  obtain ⟨e, f, rfl, he, hf⟩ := decoded_pair_parts hs₄
  refine ⟨h, small' ha ?_, small' hb ?_, small' hc ?_, small' hd ?_, small' he ?_, small' hf ?_⟩
    <;> simp only [List.length_append, length_delimit] <;> omega

private theorem compressed_complete {p : Form} {H : ℕ} (hp : p.Height H)
    (h : p.Indefinite H) :
    ∃ t s e xs, Compressed p H t s e xs ∧ |t| = 1 ∧ xs.length ≤ depth (H ^ 8) ∧
      ∀ r ∈ s :: e :: xs, r.Bounded ((H : ℤ) ^ (8 * (2 * depth (H ^ 8) + 26))) := by
  obtain ⟨hB, hM, hm, t, w, hw, hn, he⟩ := h
  rw [← Int.natCast_pow] at hm
  obtain ⟨z, hz, hmz, hnz, hu⟩ := shorten hB hM hm hw
  obtain ⟨e, ⟨s, xs, hs, hpath, em, en, hl, hrows⟩, hres⟩ := trace_of_bound hB hz hu hM
  have hv : Matches p.M (e.rep p.D) w := by
    unfold Matches at *
    simpa using dvd_sub hmz hres
  refine ⟨t, s, e, xs, ⟨hp, Form.transfer he hv, em, en.trans (hnz.trans hn), hs, hpath⟩,
    ?_, hl, ?_⟩
  · rcases he.2.2.2.1 with rfl | rfl <;> norm_num
  · intro r hr
    have hb : ((H ^ 8 : ℕ) : ℤ) ^ (2 * depth (H ^ 8) + 25) * p.M ≤
        (H : ℤ) ^ (8 * (2 * depth (H ^ 8) + 26)) := by
      apply (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤
        ((H ^ 8 : ℕ) : ℤ) ^ (2 * depth (H ^ 8) + 25))).trans
      rw [Int.natCast_pow, ← pow_succ, ← pow_mul]
    obtain ⟨a,b,c,d,f,g,k⟩ := hrows r hr
    exact ⟨a.trans hb, b.trans hb, c.trans hb, d.trans hb, f.trans hb, g.trans hb, k.trans hb⟩

private def parts (z : ℤ) := (z.toNat, (-z).toNat)

private def block (r : Row) : Block :=
  ((parts r.m, parts r.u, parts r.r, parts r.n, parts r.q, parts r.a), parts r.b)

private theorem read_parts (z : ℤ) : intOf (parts z) = z := by
  unfold intOf parts
  dsimp
  omega

private theorem read_block (r : Row) : row (block r) = r := by
  simp [row, block, read_parts]

private theorem parts_length {z : ℤ} {b : ℕ} (h : |z| ≤ (2 : ℤ) ^ b) :
    (bitEncode (parts z)).length ≤ 3 * (b + 1) + 1 := by
  have h' : |z| ≤ ((2 ^ b : ℕ) : ℤ) := by push_cast; exact h
  have hz := abs_le.mp h'
  have hp := Nat.size_le_size (show z.toNat ≤ 2 ^ b by omega)
  have hn := Nat.size_le_size (show (-z).toNat ≤ 2 ^ b by omega)
  rw [Nat.size_pow] at hp hn
  simp only [parts, PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode]
  omega

private theorem block_length {s : Row} {b : ℕ} (h : s.Bounded (2 ^ b)) :
    (bitEncode (block s)).length ≤ 110 * (b + 1) := by
  obtain ⟨h₁, h₂, h₃, h₄, h₅, h₆, h₇⟩ := h
  have := parts_length h₁
  have := parts_length h₂
  have := parts_length h₃
  have := parts_length h₄
  have := parts_length h₅
  have := parts_length h₆
  have := parts_length h₇
  simp only [block, PolyRaw.encode_pair, List.length_append, length_delimit]
  omega

private def pack (x y H : ℕ) (t : ℤ) (s e : Row) (xs : List Row) : Certificate :=
  (x, y, H, parts t, block s, block e, xs.map block)

private theorem pack_length {x y H n : ℕ} {t : ℤ} {s e : Row} {xs : List Row}
    (hH : H = 2 ^ (n + 8)) (hx : x ≤ H ^ 320) (hy : y ≤ H ^ 320) (ht : |t| ≤ 1)
    (hl : xs.length ≤ depth (H ^ 8))
    (hb : ∀ r ∈ s :: e :: xs, r.Bounded ((H : ℤ) ^ (8 * (2 * depth (H ^ 8) + 26)))) :
    (bitEncode (pack x y H t s e xs)).length ≤ budget.eval n := by
  let b := (n + 8) * (8 * (2 * depth (H ^ 8) + 26))
  have hd : depth (H ^ 8) = 80 * (n + 8) + 20 := by
    rw [depth, hH, ← pow_mul, Nat.size_pow]; omega
  have hb' : b ≤ 2000 * (n + 10) ^ 2 := by unfold b; rw [hd]; nlinarith
  have hpow : (H : ℤ) ^ (8 * (2 * depth (H ^ 8) + 26)) = 2 ^ b := by
    unfold b; rw [pow_mul 2 (n + 8), hH]; push_cast; rfl
  rw [hpow, List.forall_mem_cons, List.forall_mem_cons] at hb
  have hs := block_length hb.1
  have he := block_length hb.2.1
  have hxs := EdgeMatchingPuzzle.length_encode_list_le (xs.map block) (110 * (b + 1))
    (List.forall_mem_map.mpr fun r hr => block_length (hb.2.2 r hr))
  rw [List.length_map, ← mul_assoc 2 110, show (2 : ℕ) * 110 = 220 by decide] at hxs
  have ht' := parts_length (b := 0) (by simpa using ht : |t| ≤ 2 ^ 0)
  have hx' := Nat.size_le_size hx
  have hy' := Nat.size_le_size hy
  have hlen : (H ^ 320).size = (n + 8) * 320 + 1 := by rw [hH, ← pow_mul, Nat.size_pow]
  have hn : H.size = n + 8 + 1 := by rw [hH, Nat.size_pow]
  have hl' : xs.length ≤ 100 * (n + 10) := by omega
  have hl'' := hxs.trans (Nat.mul_le_mul hl' (show 220 * (b + 1) + 1 ≤
    220 * (2000 * (n + 10) ^ 2 + 1) + 1 by omega))
  simp only [pack, PolyRaw.encode_pair, List.length_append, length_delimit,
    BinaryNatEncoding.length_bitEncode, budget, Polynomial.eval_mul, Polynomial.eval_add,
    Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
  have hh : 100 * (n + 10) * (220 * (2000 * (n + 10) ^ 2 + 1) + 1) +
      440 * (2000 * (n + 10) ^ 2 + 1) + 2000 * (n + 10) ≤ 100000000 * (n + 10) ^ 3 := by
    nlinarith [Nat.zero_le (n ^ 3)]
  omega

/-- Every feasible decoded input admits a polynomial-length certificate. -/
theorem complete {x : List Bool} {i : BinaryQuadraticDiophantineInstance}
    (hi : bitDecode x = some i) (hf : BinaryQuadraticDiophantineFeasible i) :
    ∃ w : Certificate, (bitEncode w).length ≤ budget.eval x.length ∧ Accept i w := by
  let H := 2 ^ (x.length + 8)
  have hp : (form i).Height H := height_of_decode hi
  obtain ⟨u, v, hv⟩ := hf
  rcases Form.classify hp (x := u) (y := v) hv with ⟨a, b, ha, hb, e⟩ | h | h
  · let r : Row := ⟨0, 0, 0, 0, 0, 0, 0⟩
    refine ⟨pack a b H 0 r r [], pack_length rfl ha hb (by norm_num) (Nat.zero_le _) ?_,
      Or.inl e⟩
    simp [Row.Bounded, r]
  · obtain ⟨t, s, e, xs, hc, ht, hl, hb⟩ := compressed_complete hp h
    refine ⟨pack 0 0 H t s e xs, pack_length rfl (Nat.zero_le _) (Nat.zero_le _) ht.le hl hb,
      Or.inr (Or.inl ?_)⟩
    simpa [pack, read_parts, read_block, List.map_map, Function.comp_def] using hc
  · have hp' : (form i).swap.Height H := by
      obtain ⟨h₁,h₂,h₃,h₄,h₅,h₆,h₇⟩ := hp
      exact ⟨h₁,h₄,h₃,h₂,h₆,h₅,h₇⟩
    obtain ⟨t, s, e, xs, hc, ht, hl, hb⟩ := compressed_complete hp' h
    refine ⟨pack 0 0 H t s e xs, pack_length rfl (Nat.zero_le _) (Nat.zero_le _) ht.le hl hb,
      Or.inr (Or.inr ?_)⟩
    simpa [pack, read_parts, read_block, List.map_map, Function.comp_def] using hc

end MetaMathlibExt.Complexity.NPComplete.BinaryQuadraticDiophantine
