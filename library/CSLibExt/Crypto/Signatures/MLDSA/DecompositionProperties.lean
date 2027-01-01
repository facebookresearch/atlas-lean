/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Crypto.Signatures.MLDSA.Decompositions

/-!
# Reconstruction and uniqueness of the ML-DSA decompositions

Let `q` be a nonzero modulus and let `α = 2 * γ₂` be a nonzero radix dividing `q - 1`. For
`r s : ZMod q` and integers `a`, `b` and `β`, we prove:

* `decompose_eq_of_intCast_eq`: if `a * α + b` reduces to `r` modulo `q`, with
  `0 ≤ a < (q - 1) / α` and `-γ₂ < b ≤ γ₂`, then `decompose α r = (a, b)`;
* `decompose_add_fst_eq`: if the low part of `r` has absolute value below `γ₂ - β` and the centered
  representative `s.valMinAbs` has absolute value at most `β`, then `r + s` and `r` have the same
  high part;
* `power2Round_decompose_reconstruction_unique`: both facts, the reconstruction of `r` modulo `q`
  from its parts under Power2Round (at every width) and under Decompose, and the bound `γ₂` on the
  absolute value of the low part of Decompose.

An integer `a * α + b` as above lies in `(-γ₂, q - 1)`, and it is negative only when `a = 0`. If it
is nonnegative, it is the least nonnegative representative of `r`, and `a` and `b` are its rounded
parts. If it is negative, that representative is `q + b = (q - 1) + (b + 1)`, the wraparound case of
Decompose. The second fact is the first one applied to `r + s`.

`decompose_spec` has the reconstruction and bounds for Decompose under the further assumption
`2 * α < q`, which is not needed here.

## References

* [National Institute of Standards and Technology, *Module-Lattice-Based Digital Signature
  Standard* (§7.4, Algorithms 35–38)][nist2024fips204] (not read; unverified)
* Léo Ducas, Eike Kiltz, Tancrède Lepoint, Vadim Lyubashevsky, Peter Schwabe, Gregor Seiler,
  and Damien Stehlé, *CRYSTALS-Dilithium: A Lattice-Based Digital Signature Scheme*,
  IACR Transactions on Cryptographic Hardware and Embedded Systems, 2018(1), 238–268,
  https://doi.org/10.13154/tches.v2018.i1.238-268, §2.4 (not read; unverified)
-/

public section

namespace Cslib.Crypto.Signatures.MLDSA

-- For nonzero `q` and nonzero `α = 2 * γ₂`, each residue has rounded parts, and they determine
-- Decompose. The low part is the remainder of `r.val + γ₂ - 1` modulo `α`, minus `γ₂ - 1`.
private lemma exists_decompose_eq_ite {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (r : ZMod q) :
    ∃ hi lo : ℤ, (r.val : ℤ) = hi * α + lo ∧ -(γ₂ : ℤ) < lo ∧ lo ≤ γ₂ ∧
      decompose α r = if hi * α = (q : ℤ) - 1 then (0, lo - 1) else (hi, lo) := by
  have hpos : (0 : ℤ) < α := by exact_mod_cast NeZero.pos α
  have hdiv := Int.emod_add_ediv_mul ((r.val : ℤ) + γ₂ - 1) α
  have h0 := Int.emod_nonneg ((r.val : ℤ) + γ₂ - 1) hpos.ne'
  have h1 := Int.emod_lt_of_pos ((r.val : ℤ) + γ₂ - 1) hpos
  generalize ((r.val : ℤ) + γ₂ - 1) / α = hi at hdiv
  generalize ((r.val : ℤ) + γ₂ - 1) % α = c at hdiv h0 h1
  have hx : (r.val : ℤ) = hi * α + (c - γ₂ + 1) := by omega
  exact ⟨hi, c - γ₂ + 1, hx, by omega, by omega,
    decompose_eq_of_parts hx ⟨by omega, by omega⟩⟩

-- Reconstruction, for nonzero `q` and nonzero `α = 2 * γ₂`. Here `α` need not divide `q - 1`.
private lemma intCast_decompose {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (r : ZMod q) : (((decompose α r).1 * α + (decompose α r).2 : ℤ) : ZMod q) = r := by
  obtain ⟨hi, lo, hx, -, -, hdec⟩ := exists_decompose_eq_ite hα r
  have hr : ((r.val : ℤ) : ZMod q) = r := by rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [hdec]
  split_ifs with hw
  · rw [show 0 * (α : ℤ) + (lo - 1) = r.val - q by omega, Int.cast_sub, hr, Int.cast_natCast,
      ZMod.natCast_self, sub_zero]
  · rw [← hx, hr]

-- The low part is at most `γ₂` in absolute value, under the same assumptions.
private lemma abs_decompose_snd_le {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (r : ZMod q) : |(decompose α r).2| ≤ γ₂ := by
  obtain ⟨hi, lo, -, hl, hu, hdec⟩ := exists_decompose_eq_ite hα r
  rw [hdec, abs_le]
  split_ifs
  · exact ⟨by omega, by omega⟩
  · exact ⟨hl.le, hu⟩

-- For `1 < q` and nonzero `α = 2 * γ₂` dividing `q - 1`, the rounded high part of a number in
-- `[0, q - 1]` lies in `[0, (q - 1) / α]`, and Decompose replaces the upper endpoint by zero.
private lemma decompose_fst_bounds {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (hdvd : α ∣ q - 1) (hq : 1 < q) (r : ZMod q) :
    0 ≤ (decompose α r).1 ∧ (decompose α r).1 < ((q : ℤ) - 1) / α := by
  obtain ⟨m, hm⟩ := hdvd
  have hpos : (0 : ℤ) < α := by exact_mod_cast NeZero.pos α
  have hm' : (q : ℤ) - 1 = m * α := by
    rw [← Nat.cast_mul, mul_comm m, ← hm]
    omega
  have hm0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; omega)
  have hval : (r.val : ℤ) < q := by exact_mod_cast r.val_lt
  obtain ⟨hi, lo, hx, hl, hu, hdec⟩ := exists_decompose_eq_ite hα r
  rw [hdec, hm', Int.mul_ediv_cancel _ hpos.ne']
  split_ifs with hw
  · exact ⟨le_rfl, Int.natCast_pos.2 hm0⟩
  · have h0 : 0 < (hi + 1) * α := by rw [add_mul, one_mul]; omega
    have h1 : hi * α < (m + 1) * α := by rw [add_mul, one_mul]; omega
    have h2 : hi ≠ m := by rintro rfl; exact hw rfl
    have h3 := pos_of_mul_pos_left h0 hpos.le
    have h4 := lt_of_mul_lt_mul_right h1 hpos.le
    exact ⟨by omega, by omega⟩

/-- **Uniqueness of Decompose.** Let $q$ be nonzero, let $\alpha=2\gamma_2$ be nonzero and divide
$q-1$, and let $r\in\mathbb{Z}_q$. If integers $a$ and $b$ satisfy $r\equiv a\alpha+b\pmod q$,
$0\le a<(q-1)/\alpha$ and $-\gamma_2<b\le\gamma_2$, then $\mathrm{HighBits}(r)=a$ and
$\mathrm{LowBits}(r)=b$, the first and second entries of Decompose at radix $\alpha$. -/
lemma decompose_eq_of_intCast_eq {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (hdvd : α ∣ q - 1) {r : ZMod q} {a b : ℤ} (hr : ((a * α + b : ℤ) : ZMod q) = r)
    (ha0 : 0 ≤ a) (ha1 : a < ((q : ℤ) - 1) / α) (hb : b ∈ Set.Ioc (-(γ₂ : ℤ)) γ₂) :
    decompose α r = (a, b) := by
  obtain ⟨m, hm⟩ := hdvd
  obtain ⟨hb0, hb1⟩ := hb
  have hpos : (0 : ℤ) < α := by exact_mod_cast NeZero.pos α
  have hm' : (q : ℤ) - 1 = m * α := by
    have := NeZero.pos q
    rw [← Nat.cast_mul, mul_comm m, ← hm]
    omega
  rw [hm', Int.mul_ediv_cancel _ hpos.ne'] at ha1
  have ham : (a + 1) * α ≤ m * α := mul_le_mul_of_nonneg_right ha1 hpos.le
  rw [add_mul, one_mul] at ham
  have hval := ZMod.val_intCast (n := q) (a * α + b)
  rw [hr] at hval
  rcases ha0.eq_or_lt with rfl | ha0
  · rw [zero_mul, zero_add] at hval ham
    rcases lt_or_ge b 0 with hb' | hb'
    · -- The representative is `q + b`, whose high part `m` wraps around.
      rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)] at hval
      rw [decompose_eq_of_parts (hi := m) (lo := b + 1) (by omega) ⟨by omega, by omega⟩,
        ite_eq_left hm'.symm, add_sub_cancel_right]
    · rw [Int.emod_eq_of_lt hb' (by omega)] at hval
      rw [decompose_eq_of_parts (hi := 0) (lo := b) (by omega) ⟨by omega, by omega⟩,
        ite_eq_right (by omega)]
  · have ha2 : 1 * (α : ℤ) ≤ a * α := mul_le_mul_of_nonneg_right ha0 hpos.le
    rw [Int.emod_eq_of_lt (by omega) (by omega)] at hval
    rw [decompose_eq_of_parts hval ⟨by omega, by omega⟩, ite_eq_right (by omega)]

/-- **A small change keeps the high bits.** Let $q$ be nonzero, let $\alpha=2\gamma_2$ be nonzero
and divide $q-1$, let $\beta$ be an integer and let $r,s\in\mathbb{Z}_q$. Write $\|s\|_\infty$ for
the absolute value of the centered representative of $s$, the one in $(-q/2,q/2]$. If
$|\mathrm{LowBits}(r)|<\gamma_2-\beta$ and $\|s\|_\infty\le\beta$, then
$\mathrm{HighBits}(r+s)=\mathrm{HighBits}(r)$, where HighBits and LowBits are the first and second
entries of Decompose at radix $\alpha$. -/
lemma decompose_add_fst_eq {q α γ₂ : ℕ} [NeZero q] [NeZero α] (hα : α = 2 * γ₂)
    (hdvd : α ∣ q - 1) {β : ℤ} {r s : ZMod q} (hr : |(decompose α r).2| < γ₂ - β)
    (hs : |s.valMinAbs| ≤ β) : (decompose α (r + s)).1 = (decompose α r).1 := by
  rcases (NeZero.one_le (n := q)).eq_or_lt with rfl | hq
  · rw [Subsingleton.elim (r + s) r]
  · obtain ⟨h0, h1⟩ := decompose_fst_bounds hα hdvd hq r
    have hsum : (((decompose α r).1 * α + ((decompose α r).2 + s.valMinAbs) : ℤ) : ZMod q) =
        r + s := by
      rw [← add_assoc, Int.cast_add, ZMod.coe_valMinAbs, intCast_decompose hα]
    rw [abs_lt] at hr
    rw [abs_le] at hs
    rw [decompose_eq_of_intCast_eq hα hdvd hsum h0 h1 ⟨by omega, by omega⟩]

/-- **Reconstruction and uniqueness of the ML-DSA decompositions.** Let $q$ be nonzero, let
$\alpha=2\gamma_2$ be nonzero and divide $q-1$, and let $r\in\mathbb{Z}_q$. HighBits and LowBits are
the first and second entries of Decompose at radix $\alpha$.

(i) For every natural width $d$, the output $(r_1,r_0)$ of Power2Round satisfies
$r\equiv r_12^d+r_0\pmod q$.

(ii) $r\equiv\mathrm{HighBits}(r)\cdot 2\gamma_2+\mathrm{LowBits}(r)\pmod q$, and
$|\mathrm{LowBits}(r)|\le\gamma_2$.

(iii) If integers $a$ and $b$ satisfy $r\equiv a\cdot 2\gamma_2+b\pmod q$,
$0\le a<(q-1)/(2\gamma_2)$ and $-\gamma_2<b\le\gamma_2$, then
$(\mathrm{HighBits}(r),\mathrm{LowBits}(r))=(a,b)$.

(iv) For every integer $\beta$ and every $s\in\mathbb{Z}_q$, if
$|\mathrm{LowBits}(r)|<\gamma_2-\beta$ and $\|s\|_\infty\le\beta$, then
$\mathrm{HighBits}(r+s)=\mathrm{HighBits}(r)$. Here $\|s\|_\infty$ is the absolute value of the
centered representative of $s$, the one in $(-q/2,q/2]$.

Source: derived here, for the decompositions defined in [National Institute of Standards and
Technology, *Module-Lattice-Based Digital Signature Standard* (§7.4, Algorithms
35–38)][nist2024fips204] (not read; unverified) and in Léo Ducas et al., *CRYSTALS-Dilithium: A
Lattice-Based Digital Signature Scheme*, IACR Transactions on Cryptographic Hardware and Embedded
Systems, 2018(1), §2.4, https://doi.org/10.13154/tches.v2018.i1.238-268 (not read; unverified). -/
theorem power2Round_decompose_reconstruction_unique {q α : ℕ} [NeZero q] [NeZero α]
    (γ₂ : ℕ) (hα : α = 2 * γ₂) (hdvd : α ∣ q - 1) (r : ZMod q) :
    (∀ d : ℕ, (((power2Round d r).1 * 2 ^ d + (power2Round d r).2 : ℤ) : ZMod q) = r) ∧
    ((((decompose α r).1 * α + (decompose α r).2 : ℤ) : ZMod q) = r ∧
      |(decompose α r).2| ≤ γ₂) ∧
    (∀ a b : ℤ, ((a * α + b : ℤ) : ZMod q) = r → 0 ≤ a → a < ((q : ℤ) - 1) / α →
      b ∈ Set.Ioc (-(γ₂ : ℤ)) γ₂ → decompose α r = (a, b)) ∧
    (∀ (β : ℤ) (s : ZMod q), |(decompose α r).2| < γ₂ - β → |s.valMinAbs| ≤ β →
      (decompose α (r + s)).1 = (decompose α r).1) := by
  refine ⟨fun d ↦ ?_, ⟨intCast_decompose hα r, abs_decompose_snd_le hα r⟩,
    fun _ _ ↦ decompose_eq_of_intCast_eq hα hdvd, fun _ _ ↦ decompose_add_fst_eq hα hdvd⟩
  rw [← (power2Round_eq_iff.1 rfl).1, Int.cast_natCast, ZMod.natCast_zmod_val]

end Cslib.Crypto.Signatures.MLDSA
