/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRaw
public import Mathlib.Data.Nat.Prime.Defs
import CSLibExt.Complexity.NPComplete.MinimumEquivalentDigraphMemNP
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.NumberTheory.PrattCertificate

/-!
# Short primality certificates

A primality certificate is a list of lines `(a, [f₁, …, f_k])` of natural numbers. The number of a
line is `n = f₁ ⋯ f_k + 1`. A certificate is accepted for `q` when `q` is `2` or the number of one
of its lines, and each line satisfies `a ^ (n - 1) % n = 1` and, for every `i`,
`a ^ ((n - 1) / fᵢ) % n ≠ 1` with `fᵢ` equal to `2` or to the number of a line. The tests are those
of the Pratt certificate trees `Nat.PrattCertificate`, except that `2` needs no line. A certificate
here is a list of numbers, so that it has a canonical bitstring encoding.

An accepted certificate proves primality, every prime has one whose length is at most quadratic in
the binary length of the prime, and the check is polynomial-time. So a verifier for a problem whose
instances contain prime numbers can ask for these certificates.

## Main declarations

* `Cslib.Complexity.primalityCheck`: the check of a certificate.
* `Cslib.Complexity.polyRaw_primalityCheck`: the check is raw polynomial-time.
* `Cslib.Complexity.prime_of_primalityCheck`: an accepted certificate proves primality.
* `Cslib.Complexity.exists_primalityCheck`: every prime has a short accepted certificate.
-/

public section

namespace Cslib.Complexity

open MetaMathlibExt BitstringEncoding PolynomialEncoding
open MetaMathlibExt.Complexity.NPComplete.MinimumEquivalentDigraph (length_encode_list_le)

/-! ### The check -/

/-- Whether `q` is `2` or the number `f₁ ⋯ f_k + 1` of a line `(a, [f₁, …, f_k])` of `c`. -/
private def listed (c : List (ℕ × List ℕ)) (q : ℕ) : Bool :=
  decide (q = 2) || c.any fun l => decide (l.2.prod + 1 = q)

/-- The test of the line `l` of the certificate `c`. -/
private def lineOK (c : List (ℕ × List ℕ)) (l : ℕ × List ℕ) : Bool :=
  decide (l.1 ^ l.2.prod % (l.2.prod + 1) = 1) &&
    l.2.all fun f => !decide (l.1 ^ (l.2.prod / f) % (l.2.prod + 1) = 1) && listed c f

/-- **Checking a primality certificate.** A line is a pair $(a, (f_1, \dots, f_k))$ of a natural
number and a list of natural numbers, and the number of the line is $n = f_1 \cdots f_k + 1$. For a
list $c$ of lines and a natural number $q$, the check accepts when $q$ is $2$ or the number of a
line of $c$, and every line $(a, (f_1, \dots, f_k))$ of $c$, with number $n$, passes these tests:
the remainder of $a^{n-1}$ modulo $n$ is $1$ and, for every $i$, the remainder of
$a^{\lfloor (n-1)/f_i \rfloor}$ modulo $n$ is not $1$ and $f_i$ is $2$ or the number of a line of
$c$. -/
def primalityCheck (c : List (ℕ × List ℕ)) (q : ℕ) : Bool := c.all (lineOK c) && listed c q

/-! ### Polynomial time -/

section PolyTime

open PolyRaw

variable {α : Type} [BitstringEncoding α]

private theorem polyListed {c : α → List (ℕ × List ℕ)} {q : α → ℕ} (hc : PolyRaw c)
    (hq : PolyRaw q) : PolyRaw (fun a => listed (c a) (q a)) := by
  have h₂ : PolyRaw (fun a => decide (q a = 2)) := comp (pair hq (const 2)) natEq
  have hl : PolyRaw (fun p : α × (ℕ × List ℕ) => decide (p.2.2.prod + 1 = q p.1)) :=
    comp (pair (natAdd (listProd snd_snd) (const 1)) (comp fst hq)) natEq
  exact boolOp (· || ·) h₂ (any_comp hc hl)

/-- **Primality certificates are checked in polynomial time.** If a map $c$ from $\alpha$ to lists
of lines and a map $q : \alpha \to \mathbb{N}$ are raw polynomial-time, then so is the test sending
$x$ to whether the check accepts the list $c(x)$ for the number $q(x)$.

Source: derived here. -/
theorem polyRaw_primalityCheck {c : α → List (ℕ × List ℕ)} {q : α → ℕ} (hc : PolyRaw c)
    (hq : PolyRaw q) : PolyRaw (fun x => primalityCheck (c x) (q x)) := by
  have ha : PolyRaw (fun p : α × (ℕ × List ℕ) => p.2.1) := snd_fst
  have hn : PolyRaw (fun p : α × (ℕ × List ℕ) => p.2.2.prod) := listProd snd_snd
  have hn' := natAdd hn (const 1)
  have h₁ : PolyRaw (fun p : α × (ℕ × List ℕ) =>
      decide (p.2.1 ^ p.2.2.prod % (p.2.2.prod + 1) = 1)) :=
    comp (pair (natPowMod ha hn hn' fun _ => Nat.succ_ne_zero _) (const 1)) natEq
  have hf : PolyRaw (fun p : (α × (ℕ × List ℕ)) × ℕ =>
      decide (p.1.2.1 ^ (p.1.2.2.prod / p.2) % (p.1.2.2.prod + 1) = 1)) :=
    comp (pair (natPowMod (comp fst ha) (natDiv (comp fst hn) snd) (comp fst hn')
      fun _ => Nat.succ_ne_zero _) (const 1)) natEq
  have hl : PolyRaw (fun p : (α × (ℕ × List ℕ)) × ℕ => listed (c p.1.1) p.2) :=
    polyListed (comp (comp fst fst) hc) snd
  have hline := boolOp (· && ·) h₁ (all_comp (l := fun p : α × (ℕ × List ℕ) => p.2.2)
    (p := fun p f =>
      !decide (p.2.1 ^ (p.2.2.prod / f) % (p.2.2.prod + 1) = 1) && listed (c p.1) f)
    snd_snd (boolOp (fun s t => !s && t) hf hl))
  exact boolOp (· && ·) (all_comp (p := fun x l => lineOK (c x) l) hc hline) (polyListed hc hq)

end PolyTime

/-! ### Soundness -/

private theorem cast_pow_eq_one {n : ℕ} (hn : n ≠ 0) (a e : ℕ) :
    (a : ZMod (n + 1)) ^ e = 1 ↔ a ^ e % (n + 1) = 1 := by
  have h := ZMod.natCast_eq_natCast_iff' (a ^ e) 1 (n + 1)
  rwa [Nat.mod_eq_of_lt (show 1 < n + 1 by omega), Nat.cast_pow, Nat.cast_one] at h

/-- **Primality certificates are sound.** If the check accepts some list of lines for the natural
number $q$, then $q$ is prime.

Source: derived here from `Nat.prime_iff_nonempty_prattCertificate`. -/
theorem prime_of_primalityCheck {c : List (ℕ × List ℕ)} {q : ℕ} (h : primalityCheck c q = true) :
    q.Prime := by
  simp only [primalityCheck, Bool.and_eq_true, List.all_eq_true] at h
  obtain ⟨hc, hq⟩ := h
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    simp only [listed, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq
    obtain rfl | ⟨⟨a, fs⟩, hl, rfl⟩ := hq
    · exact Nat.prime_two
    have hline := hc _ hl
    simp only [lineOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, Bool.not_eq_true',
      decide_eq_false_iff_not] at hline
    obtain ⟨hone, hf⟩ := hline
    have h0 : fs.prod ≠ 0 := fun h0 => by
      simpa [listed] using (hf 0 (List.prod_eq_zero_iff.1 h0)).2
    refine (Nat.prime_iff_nonempty_prattCertificate _).2 ⟨.node _ (by dsimp only; omega) a fs rfl
      ((cast_pow_eq_one h0 _ _).2 hone) (fun f hfs => mt (cast_pow_eq_one h0 _ _).1 (hf f hfs).1)
      fun f hfs => Classical.choice ((Nat.prime_iff_nonempty_prattCertificate f).1 ?_)⟩
    exact ih f (Nat.lt_succ_of_le (Nat.le_of_dvd (Nat.pos_of_ne_zero h0) (List.dvd_prod hfs)))
      (hf f hfs).2

/-! ### Short certificates exist -/

private theorem listed_mono {c c' : List (ℕ × List ℕ)} (h : c ⊆ c') {q : ℕ}
    (hq : listed c q = true) : listed c' q = true := by
  simp only [listed, Bool.or_eq_true, decide_eq_true_eq, List.any_eq_true] at hq ⊢
  exact hq.imp_right fun ⟨l, hl, e⟩ => ⟨l, h hl, e⟩

private theorem lineOK_mono {c c' : List (ℕ × List ℕ)} (h : c ⊆ c') {l : ℕ × List ℕ}
    (hl : lineOK c l = true) : lineOK c' l = true := by
  simp only [lineOK, Bool.and_eq_true, List.all_eq_true] at hl ⊢
  exact ⟨hl.1, fun f hf => ⟨(hl.2 f hf).1, listed_mono h (hl.2 f hf).2⟩⟩

private theorem sum_log2_le (l : List ℕ) (h : ∀ f ∈ l, 2 ≤ f) :
    (l.map Nat.log2).sum ≤ l.prod.log2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    have ha := h a List.mem_cons_self
    have hl : l.prod ≠ 0 := by
      rw [Ne, List.prod_eq_zero_iff]
      exact fun h0 => absurd (h 0 (List.mem_cons_of_mem a h0)) (by omega)
    have := ih fun f hf => h f (List.mem_cons_of_mem a hf)
    rw [List.map_cons, List.sum_cons, List.prod_cons,
      Nat.le_log2 (Nat.mul_ne_zero (by omega) hl), pow_add]
    exact Nat.mul_le_mul (Nat.log2_self_le (by omega))
      ((Nat.pow_le_pow_right two_pos this).trans (Nat.log2_self_le hl))

private theorem length_encode_factors_le (l : List ℕ) (h : ∀ f ∈ l, 2 ≤ f) :
    (bitEncode l).length ≤ 5 * l.prod.log2 := by
  refine le_trans ?_ (Nat.mul_le_mul_left 5 (sum_log2_le l h))
  induction l with
  | nil => simp [PolyRaw.encode_nil]
  | cons a l ih =>
    have h₁ := ih fun f hf => h f (List.mem_cons_of_mem a hf)
    have ha := h a List.mem_cons_self
    have h₂ : a.size ≤ a.log2 + 1 := Nat.size_le.2 Nat.lt_log2_self
    have h₃ : 1 ≤ a.log2 := (Nat.le_log2 (by omega)).2 (by simpa using ha)
    simp only [PolyRaw.encode_cons, List.length_append, length_delimit,
      BinaryNatEncoding.length_bitEncode, List.map_cons, List.sum_cons]
    omega

private theorem log2_lt_size {n : ℕ} (hn : n ≠ 0) : n.log2 < n.size :=
  (Nat.log2_lt hn).2 (Nat.lt_size_self n)

private theorem exists_lines {q : ℕ} (hq : q.Prime) :
    ∃ c, primalityCheck c q = true ∧ c.length ≤ q.log2 ∧
      ∀ l ∈ c, (bitEncode l).length ≤ 7 * q.size + 1 := by
  induction q using Nat.strong_induction_on with
  | _ q ih =>
    obtain rfl | h2 := eq_or_ne q 2
    · exact ⟨[], by simp [primalityCheck, listed], by simp, by simp⟩
    obtain ⟨m, rfl⟩ := hq.odd_of_ne_two h2
    have hm : m ≠ 0 := by rintro rfl; exact hq.ne_one rfl
    have hlt {f : ℕ} (hf : f ∈ m.primeFactorsList) : f < 2 * m + 1 := by
      have := Nat.le_of_mem_primeFactorsList hf
      omega
    choose! C hC hlen hsize using fun f (hf : f ∈ m.primeFactorsList) =>
      ih f (hlt hf) (Nat.prime_of_mem_primeFactorsList hf)
    obtain ⟨a, ha, hd⟩ := reverse_lucas_primality _ hq
    rw [Nat.add_sub_cancel, ← ZMod.natCast_zmod_val a, cast_pow_eq_one (by omega)] at ha
    have hprod : (2 :: m.primeFactorsList).prod = 2 * m := by
      rw [List.prod_cons, Nat.prod_primeFactorsList hm]
    have hfac : ∀ f ∈ 2 :: m.primeFactorsList, f.Prime ∧ f ∣ 2 * m := by
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨⟨Nat.prime_two, dvd_mul_right _ _⟩, fun f hf =>
        ⟨Nat.prime_of_mem_primeFactorsList hf, (Nat.dvd_of_mem_primeFactorsList hf).mul_left 2⟩⟩
    have hsub {f : ℕ} (hf : f ∈ m.primeFactorsList) :
        C f ⊆ (a.val, 2 :: m.primeFactorsList) :: m.primeFactorsList.flatMap C :=
      fun l hl => List.mem_cons_of_mem _ (List.mem_flatMap.2 ⟨f, hf, hl⟩)
    simp only [primalityCheck, Bool.and_eq_true, List.all_eq_true] at hC
    refine ⟨(a.val, 2 :: m.primeFactorsList) :: m.primeFactorsList.flatMap C, ?_, ?_, ?_⟩
    · simp only [primalityCheck, Bool.and_eq_true, List.all_eq_true]
      refine ⟨fun l hl => ?_, by simp [listed, Nat.prod_primeFactorsList hm]⟩
      rcases List.mem_cons.1 hl with rfl | hl
      · simp only [lineOK, hprod, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
          Bool.not_eq_true', decide_eq_false_iff_not]
        refine ⟨ha, fun f hf => ⟨?_, ?_⟩⟩
        · have h := hd f (hfac f hf).1 (by rw [Nat.add_sub_cancel]; exact (hfac f hf).2)
          rwa [Nat.add_sub_cancel, ← ZMod.natCast_zmod_val a, Ne, cast_pow_eq_one (by omega)] at h
        · rcases List.mem_cons.1 hf with rfl | hf
          · simp [listed]
          · exact listed_mono (hsub hf) (hC f hf).2
      · obtain ⟨f, hf, hl⟩ := List.mem_flatMap.1 hl
        exact lineOK_mono (hsub hf) ((hC f hf).1 l hl)
    · have h := (List.sum_le_sum hlen).trans (sum_log2_le m.primeFactorsList fun f hf =>
        (Nat.prime_of_mem_primeFactorsList hf).two_le)
      rw [Nat.prod_primeFactorsList hm] at h
      rw [List.length_cons, List.length_flatMap, Nat.le_log2 (by omega)]
      refine (Nat.pow_le_pow_right two_pos (Nat.succ_le_succ h)).trans ?_
      have := Nat.log2_self_le hm
      rw [pow_succ]
      omega
    · intro l hl
      rcases List.mem_cons.1 hl with rfl | hl
      · have h₁ := length_encode_factors_le _ fun f hf => (hfac f hf).1.two_le
        have h₂ := log2_lt_size (show 2 * m ≠ 0 by omega)
        have h₃ := Nat.size_le_size (show 2 * m ≤ 2 * m + 1 by omega)
        have h₄ := Nat.size_le_size (ZMod.val_lt a).le
        rw [hprod] at h₁
        rw [PolyRaw.encode_pair, List.length_append, length_delimit,
          BinaryNatEncoding.length_bitEncode]
        omega
      · obtain ⟨f, hf, hl⟩ := List.mem_flatMap.1 hl
        have := Nat.size_le_size (hlt hf).le
        exact (hsize f hf l hl).trans (by omega)

/-- **Every prime has a short primality certificate.** For every prime $q$ there is a list of lines
that the check accepts for $q$ and whose canonical bitstring encoding has at most $17 s^2$ bits,
where $s$ is the length of the binary representation of $q$.

Source: derived here from Mathlib's `reverse_lucas_primality`. -/
theorem exists_primalityCheck {q : ℕ} (hq : q.Prime) :
    ∃ c, primalityCheck c q = true ∧ (bitEncode c).length ≤ 17 * q.size ^ 2 := by
  obtain ⟨c, hc, hlen, hsize⟩ := exists_lines hq
  have h := log2_lt_size hq.ne_zero
  refine ⟨c, hc, (length_encode_list_le c _ hsize).trans ?_⟩
  calc c.length * (2 * (7 * q.size + 1) + 1) ≤ q.size * (17 * q.size) :=
        Nat.mul_le_mul (hlen.trans h.le) (by omega)
    _ = 17 * q.size ^ 2 := by ring

end Cslib.Complexity
