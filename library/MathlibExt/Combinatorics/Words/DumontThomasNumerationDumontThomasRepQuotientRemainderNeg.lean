/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Words.DumontThomasNumeration
import MathlibExt.Combinatorics.Words.DumontThomasNegativeOffset
import all MathlibExt.Combinatorics.Words.DumontThomasRepresentationOrder

/-!
# Quotient and remainder for negative Dumont–Thomas representations

For a substitution with a two-sided periodic point of least period $p$ and growing seed,
`dumontThomasRep_quotient_remainder_neg` splits the complement representation of a position
$-N \le -2$ into the representation of its $u$-quotient $q$ and a chain of $p$ admissible pairs.
The chain starts at the letter $u_q$ and selects the letter $u_{-N}$. If the original chain has
just $p$ pairs, the quotient is $-1$.

## References

* Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for ℤ*,
  INTEGERS 24 (2024), Article A112, pp. 1–27: Definition 4.7 and the negative case of
  Lemma 4.9 (pp. 14–16).
  <https://math.colgate.edu/~integers/y112/y112.pdf>
* The proof follows `MetaMathlibExt.dumontThomasRep_quotient_remainder_pos` in
  `MathlibExt/Combinatorics/Words/DumontThomasNumeration.lean`. The bound that keeps the
  quotient at most $-2$ uses the private lemma `neg_interval_upper` of
  `MathlibExt/Combinatorics/Words/DumontThomasRepresentationOrder.lean`.
-/

namespace MetaMathlibExt

open dumontThomasRepresentationOrderProof

@[expose] public section

/-- **Quotient and remainder for negative positions.** Let $\eta$ be a substitution on an
alphabet $A$ and let $u : \mathbb{Z} \to A$ be a two-sided periodic point of $\eta$ with least
period $p$ whose seed letters $u_{-1}$ and $u_0$ are both growing. Let $N \ge 2$ and $k$ be
natural numbers with $p \mid k$ and $N \le |\eta^k(u_{-1})|$, and let
$(m_i, a_i)_{0 \le i \le k-1}$ be a $u_{-1}$-admissible sequence with
$\eta^{p-1}(m_{k-1}) \cdots \eta^0(m_{k-p})\, a_{k-p} \ne \eta^p(u_{-1})$ and
$u_{-|\eta^k(u_{-1})|} \cdots u_{-N-1} = \eta^{k-1}(m_{k-1}) \cdots \eta^0(m_0)$. Let
$q = |\eta^{k-p-1}(m_{k-1}) \cdots \eta^0(m_p)| - |\eta^{k-p}(u_{-1})| \in \mathbb{Z}$ and
$r = |\eta^{p-1}(m_{p-1}) \cdots \eta^0(m_0)|$. Then $r < |\eta^p(u_q)|$ and the letter of
$\eta^p(u_q)$ at position $r$, counting from $0$, is $u_{-N}$; the word
$1\, |m_{k-1}| \cdots |m_p|$ is the Dumont–Thomas complement representation of $q$ for $\eta$,
$u$ and $p$; and $(m_i, a_i)_{0 \le i \le p-1}$ is $u_q$-admissible.

Source: Sébastien Labbé and Jana Lepšová, *Dumont-Thomas Complement Numeration Systems for
ℤ*, INTEGERS 24 (2024), Article A112, Lemma 4.9 (with the `u`-quotient and `u`-remainder of
Section 4).
The source assumes a finite alphabet (§2, p. 5); the extension to arbitrary alphabets
is derived here. -/
public theorem dumontThomasRep_quotient_remainder_neg {A : Type*} (η : A → List A)
    (u : ℤ → A) (p : ℕ) (hu : IsPeriodicPointWithGrowingSeed η u p) (N k : ℕ)
    (s : ℕ → List A × A) (hN : 2 ≤ N) (hk : p ∣ k)
    (hNk : N ≤ (morphIterate η k [u (-1)]).length)
    (hs : IsLetterAdmissibleSequence η (u (-1)) s (k - 1))
    (htop : ((List.range p).map fun t => morphIterate η (p - 1 - t) (s (k - 1 - t)).1).flatten ++
      [(s (k - p)).2] ≠ morphIterate η p [u (-1)])
    (hpre : (List.range ((morphIterate η k [u (-1)]).length - N)).map
        (fun t : ℕ => u ((t : ℤ) - (morphIterate η k [u (-1)]).length)) =
      ((List.range k).reverse.map fun j => morphIterate η j (s j).1).flatten) :
    (morphIterate η p [u ((∑ j ∈ Finset.range (k - p),
        (morphIterate η j (s (j + p)).1).length : ℕ) -
        ((morphIterate η (k - p) [u (-1)]).length : ℤ))])[
        ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length]? = some (u (-N)) ∧
      IsDumontThomasRep η u p
        ((∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ) -
          ((morphIterate η (k - p) [u (-1)]).length : ℤ))
        (1 :: (List.range (k - p)).reverse.map fun j => (s (j + p)).1.length) ∧
      IsLetterAdmissibleSequence η
        (u ((∑ j ∈ Finset.range (k - p), (morphIterate η j (s (j + p)).1).length : ℕ) -
          ((morphIterate η (k - p) [u (-1)]).length : ℤ))) s (p - 1) := by
  let t := fun j => s (j + p)
  let b := k - p
  let L := fun n => (morphIterate η n [u (-1)]).length
  let q : ℤ := ((∑ j ∈ Finset.range b, (morphIterate η j (t j).1).length : ℕ) : ℤ) - L b
  let r := ∑ j ∈ Finset.range p, (morphIterate η j (s j).1).length
  change (morphIterate η p [u q])[r]? = some (u (-N)) ∧
    IsDumontThomasRep η u p q (1 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
    IsLetterAdmissibleSequence η (u q) s (p - 1)
  have hper := hu.isTwoSidedPeriodicPoint
  have hη : IsNonErasing η := hu.1.isNonErasing
  have hp : 0 < p := hper.one_le
  have hkpos : 0 < k := by
    by_contra! h
    simp [Nat.eq_zero_of_le_zero h, morphIterate_zero] at hNk
    omega
  have hpk : p ≤ k := Nat.le_of_dvd hkpos hk
  have terminal {w v : List A} {a : A} (h : w ++ [a] <+: v) : v[w.length]? = some a := by
    obtain ⟨more, rfl⟩ := h
    rw [List.getElem?_append_left (by simp), List.getElem?_concat_length]
  -- In a left seed image at a multiple of the period, position `i` holds `u (i - L n)`.
  have left_terminal {w : List A} {n : ℕ} {a : A} (hd : p ∣ n)
      (h : w ++ [a] <+: morphIterate η n [u (-1)]) : u ((w.length : ℤ) - L n) = a := by
    have hi : w.length < L n := Nat.lt_of_succ_le (by simpa using h.length_le)
    have he := terminal h
    rw [hper.iterate_left_seed n hd, List.getElem?_map, List.getElem?_reverse (by simpa using hi),
      List.length_range, List.getElem?_range (by dsimp only [L] at hi; omega),
      Option.map_some, Option.some.injEq] at he
    rw [← he]
    congr 1
    dsimp only [L] at hi ⊢
    omega
  have hNletter : (s 0).2 = u (-N) := by
    have h := expansion_prefix η hkpos hs
    have hlen : (expansion η k s).length = L k - N := by
      rw [expansion, ← hpre]
      simp [L]
    have he := left_terminal hk h
    rw [hlen] at he
    rw [← he]
    congr 1
    dsimp only [L] at hNk ⊢
    omega
  -- Removing one period leaves either `-1` or a shorter negative expansion.
  have htrunc :
      IsDumontThomasRep η u p q (1 :: (List.range b).reverse.map fun j => (t j).1.length) ∧
        IsLetterAdmissibleSequence η (u q) s (p - 1) := by
    by_cases heq : k = p
    · have hb : b = 0 := Nat.sub_eq_zero_of_le heq.le
      have hq : q = -1 := by simp [q, hb, L, morphIterate_zero]
      refine ⟨?_, ?_⟩
      · simpa only [hq, hb, List.range_zero, List.reverse_nil, List.map_nil] using
          isDumontThomasRep_neg_one η u p
      · simpa only [hq, heq] using hs
    have hb : 0 < b := Nat.sub_pos_of_lt (lt_of_le_of_ne hpk (Ne.symm heq))
    have hd : p ∣ b := Nat.dvd_sub hk (dvd_refl p)
    have hpb : p ≤ b := Nat.le_of_dvd hb hd
    have ht : IsLetterAdmissibleSequence η (u (-1)) t (b - 1) := by
      refine ⟨fun i hi => ?_, ?_⟩
      · simpa only [t, Nat.add_right_comm i p 1] using hs.1 (i + p) (by dsimp [b] at hi; omega)
      · simpa only [t, show b - 1 + p = k - 1 by dsimp [b]; omega] using hs.2
    have hw : (expansion η b t).length =
        ∑ j ∈ Finset.range b, (morphIterate η j (t j).1).length := expansion_length η b t
    have hqpre := expansion_prefix η hb ht
    have hlet : (s p).2 = u q := by
      have h := left_terminal hd hqpre
      rw [hw] at h
      simpa only [t, Nat.zero_add] using h.symm
    have htop' : ((List.range p).map fun i =>
        morphIterate η (p - 1 - i) (t (b - 1 - i)).1).flatten ++ [(t (b - p)).2] ≠
          morphIterate η p [u (-1)] := by
      convert htop using 3
      · apply List.map_congr_left
        intro i hi
        have := List.mem_range.mp hi
        simp only [t, show b - 1 - i + p = k - 1 - i by dsimp [b] at hpb ⊢; omega]
      · simp only [t, show b - p + p = k - p by dsimp [b] at hpb ⊢; omega]
    have hbound : (expansion η b t).length + 2 ≤ L b := by
      have hup := neg_interval_upper hper hη hpb t ht htop'
      have hpos := List.length_pos_iff.mpr (morphIterate_singleton_ne_nil hη (b - p) (u (-1)))
      dsimp only [seedSpan] at hup
      dsimp only [L]
      omega
    have hrep := IsDumontThomasRep.of_neg_offset hper hb hd ht htop'
    simp only at hrep
    change (expansion η b t).length + 2 ≤ L b →
      IsDumontThomasRep η u p ((expansion η b t).length - (L b : ℤ)) _ at hrep
    refine ⟨?_, ?_⟩
    · simpa only [q, hw] using hrep hbound
    refine ⟨fun i hi => hs.1 i (by omega), ?_⟩
    simpa only [Nat.sub_add_cancel hp, hlet] using hs.1 (p - 1) (by dsimp [b] at hb; omega)
  refine ⟨?_, htrunc⟩
  have h := IsLetterAdmissibleSequence.expansion_prefix η s (p - 1) (u q) htrunc.2
  rw [Nat.sub_add_cancel hp] at h
  dsimp only [r]
  rw [← hNletter, ← expansion_length η p s]
  exact terminal h

end

end MetaMathlibExt
