/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.CountingAppearancesProgressions
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.ModEq
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.Tactic.Ring

/-!
# Bordered determinants and free integers for two distinct primes

Rotating the first row to the bottom turns the signed bordered determinant for any natural
moduli into the determinant of a symmetric ones-diagonal matrix with a final diagonal entry
of one. For two distinct primes and any two residues, `freeCount_two_primes` identifies this
signed determinant with the number of integers between one and the product of the primes
that avoid both chosen classes. The Chinese remainder theorem gives one representative per
pair of remainders in that interval. The last section states that correspondence for any
coprime pair of positive moduli, as the recurrences for the available and free counts use it.

## References

* Florian Pausinger, *Counting Appearances of Integers in Sets of Arithmetic Progressions*,
  INTEGERS **26** (2026), Article A50, pp. 1–10, Lemmas 1 and 5 and Section 5.
  <https://math.colgate.edu/~integers/aa50/aa50.pdf>

Source: Florian Pausinger, "Counting Appearances of Integers in Sets of Arithmetic
Progressions", *INTEGERS* 26 (2026), Article A50
(<https://math.colgate.edu/~integers/aa50/aa50.pdf>), DOI `10.5281/zenodo.19949416`.
-/

set_option autoImplicit false

@[expose] public section

namespace MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted

/-- **Bordered ones-diagonal matrix.** For natural numbers $p_1, \dots, p_k$, the
$(k+1) \times (k+1)$ integer matrix whose first row consists of ones and whose row $i + 1$, for
$1 \le i \le k$, has $p_i$ in column $i$ and $1$ in every other column. Equivalently, it is the
$k \times k$ matrix with diagonal entries $p_1, \dots, p_k$ and all other entries $1$, with a
column of ones appended on the right and then a row of ones placed on top. -/
def borderedOnesDiag {k : ℕ} (p : Fin k → ℕ) :
    Matrix (Fin (k + 1)) (Fin (k + 1)) ℤ :=
  fun i j => if i = 0 then 1
    else if h : j.val + 1 = i.val then
      (p ⟨j.val, by have hi := i.isLt; omega⟩ : ℤ)
    else 1

/-- **Bordered ones-diagonal determinant.** For natural numbers $p_1, \dots, p_k$, the integer
$F_k(p_1, \dots, p_k)$ is $(-1)^k$ times the determinant of the bordered ones-diagonal matrix of
$p_1, \dots, p_k$: the $(k+1) \times (k+1)$ integer matrix whose first row consists of ones and
whose row $i + 1$, for $1 \le i \le k$, has $p_i$ in column $i$ and $1$ in every other column. -/
def borderedOnesDiagDet {k : ℕ} (p : Fin k → ℕ) : ℤ :=
  (-1 : ℤ) ^ k * (borderedOnesDiag p).det

/-- **Bordered determinant with a symmetric border.** For natural numbers $p_1, \dots, p_k$,
the signed bordered determinant is the determinant of the $(k+1) \times (k+1)$ matrix with
$p_1, \dots, p_k, 1$ on the diagonal and $1$ in every off-diagonal entry. -/
theorem borderedOnesDiagDet_eq_det_snoc_one {k : ℕ} (p : Fin k → ℕ) :
    borderedOnesDiagDet p =
      (Matrix.of (fun i j : Fin (k + 1) =>
        if i = j then ((Fin.snoc p 1 : Fin (k + 1) → ℕ) i : ℤ) else 1)).det := by
  have hrot : (borderedOnesDiag p).submatrix (finRotate (k + 1)) id =
      Matrix.of (fun i j : Fin (k + 1) =>
        if i = j then ((Fin.snoc p 1 : Fin (k + 1) → ℕ) i : ℤ) else 1) := by
    ext i j
    simp only [Matrix.submatrix_apply, id_eq, Matrix.of_apply]
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp [borderedOnesDiag]
    · rw [show finRotate (k + 1) i.castSucc = i.succ from finRotate_of_lt i.isLt]
      by_cases hij : i.castSucc = j
      · subst j
        simp [borderedOnesDiag]
      · have hval : j.val ≠ i.val := fun h => hij (Fin.ext h.symm)
        simp [borderedOnesDiag, hij, hval]
  rw [← hrot, borderedOnesDiagDet, Matrix.det_permute]
  simp

/-- **Free count.** For natural numbers $p_1, \dots, p_k$ and $r_1, \dots, r_k$, let $\gamma(n)$
be the number of indices $i$ with $n \equiv r_i \pmod{p_i}$. The free count is the number of
integers $n$ with $1 \le n \le p_1 \cdots p_k$ and $\gamma(n) = 0$.

When $p_1, \dots, p_k$ are the first $k$ primes, this is the count $\mathrm{free}(k)$ of
Pausinger's paper. -/
def freeCount {k : ℕ} (p r : Fin k → ℕ) : ℕ :=
  ((Finset.Icc 1 (∏ i, p i)).filter
    (fun n => residueHitCount p r n = 0)).card

/-- **Lemma 5, free count.** Let $p$ and $q$ be distinct primes and let $r_1, r_2$ be natural
numbers. Then the number of integers $n$ with $1 \le n \le pq$ such that
$n \not\equiv r_1 \pmod p$ and $n \not\equiv r_2 \pmod q$ equals $F_2(p, q)$, where
$$F_2(p, q) = \det \begin{pmatrix} 1 & 1 & 1 \\ p & 1 & 1 \\ 1 & q & 1 \end{pmatrix}.$$

Source: Florian Pausinger, "Counting Appearances of Integers in
Sets of Arithmetic Progressions", Lemma 5. -/
theorem freeCount_two_primes (p q : ℕ) (hp : p.Prime)
    (hq : q.Prime) (hpq : p ≠ q) (r : Fin 2 → ℕ) :
    (freeCount ![p, q] r : ℤ) = borderedOnesDiagDet ![p, q] := by
  have hcount : freeCount ![p, q] r = (p - 1) * (q - 1) := by
    have hprod : ∏ i, ![p, q] i = p * q := by simp [Fin.prod_univ_two]
    have hhit (n : ℕ) : residueHitCount ![p, q] r n = 0 ↔
        n % p ≠ r 0 % p ∧ n % q ≠ r 1 % q := by
      simp [residueHitCount, Fin.forall_fin_two]
    rw [freeCount, hprod]
    let allowedP := (Finset.range p).erase (r 0 % p)
    let allowedQ := (Finset.range q).erase (r 1 % q)
    have hcop := (Nat.coprime_primes hp hq).2 hpq
    have hcard : ((Finset.Icc 1 (p * q)).filter (fun n => residueHitCount ![p, q] r n = 0)).card =
        (allowedP ×ˢ allowedQ).card := by
      refine Finset.card_nbij (fun n => (n % p, n % q)) ?_ ?_ ?_
      · intro n hn
        obtain ⟨hnp, hnq⟩ := (hhit n).mp (Finset.mem_filter.mp hn).2
        exact Finset.mk_mem_product
          (Finset.mem_erase.mpr ⟨hnp, Finset.mem_range.mpr (Nat.mod_lt n hp.pos)⟩)
          (Finset.mem_erase.mpr ⟨hnq, Finset.mem_range.mpr (Nat.mod_lt n hq.pos)⟩)
      · intro x hx y hy hxy
        obtain ⟨hx₁, hx₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hx).1
        obtain ⟨hy₁, hy₂⟩ := Finset.mem_Icc.mp (Finset.mem_filter.mp hy).1
        have hmod := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp
          ⟨congrArg Prod.fst hxy, congrArg Prod.snd hxy⟩
        apply hmod.eq_of_abs_lt
        rw [abs_lt]
        constructor <;> push_cast <;> omega
      · rintro ⟨a, b⟩ hab
        obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
        obtain ⟨ha_ne, ha_lt⟩ := Finset.mem_erase.mp ha
        obtain ⟨hb_ne, hb_lt⟩ := Finset.mem_erase.mp hb
        let c := Nat.chineseRemainder hcop a b
        have hc := Nat.chineseRemainder_lt_mul hcop a b hp.ne_zero hq.ne_zero
        -- The representative of the zero class modulo `p * q` is the right endpoint.
        let n := if (c : ℕ) = 0 then p * q else (c : ℕ)
        have hn : n ∈ Finset.Icc 1 (p * q) := by
          apply Finset.mem_Icc.mpr
          dsimp only [n]
          split_ifs with hzero
          · exact ⟨Nat.mul_pos hp.pos hq.pos, le_rfl⟩
          · exact ⟨Nat.pos_of_ne_zero hzero, hc.le⟩
        have hmod : n ≡ (c : ℕ) [MOD p * q] := by
          dsimp only [n]
          split_ifs with hzero
          · rw [hzero, Nat.modEq_zero_iff_dvd]
          · rfl
        have hnp : n % p = a := calc
          n % p = a % p := (hmod.of_mul_right q).trans c.prop.1
          _ = a := Nat.mod_eq_of_lt (Finset.mem_range.mp ha_lt)
        have hnq : n % q = b := calc
          n % q = b % q := (hmod.of_mul_left p).trans c.prop.2
          _ = b := Nat.mod_eq_of_lt (Finset.mem_range.mp hb_lt)
        exact ⟨n, Finset.mem_filter.mpr ⟨hn, (hhit n).mpr ⟨hnp ▸ ha_ne, hnq ▸ hb_ne⟩⟩,
          Prod.ext hnp hnq⟩
    rw [hcard]
    simp [allowedP, allowedQ, Finset.card_product, Finset.card_erase_of_mem,
      Nat.mod_lt, hp.pos, hq.pos]
  have hdet : borderedOnesDiagDet ![p, q] = ((p : ℤ) - 1) * ((q : ℤ) - 1) := by
    rw [borderedOnesDiagDet, Matrix.det_fin_three]
    norm_num [borderedOnesDiag, Fin.val_one, Fin.val_two]
    ring
  rw [hcount, hdet, Nat.cast_mul, Nat.cast_sub hp.one_lt.le, Nat.cast_sub hq.one_lt.le,
    Nat.cast_one]

/-! ### Chinese remainder counting -/

/-- For `0 < m`, the representative of `n` modulo `m` in the interval `[1, m]`: the remainder
`n % m`, with `m` in place of `0`. -/
def intervalRep (m n : ℕ) : ℕ :=
  if n % m = 0 then m else n % m

/-- For `0 < m`, the representative `intervalRep m n` lies in `[1, m]`. -/
private theorem intervalRep_mem (m n : ℕ) (hm : 0 < m) :
    intervalRep m n ∈ Finset.Icc 1 m := by
  rw [intervalRep, Finset.mem_Icc]
  split_ifs with h
  · exact ⟨hm, le_rfl⟩
  · exact ⟨Nat.pos_of_ne_zero h, (Nat.mod_lt n hm).le⟩

/-- The representative `intervalRep m n` is congruent to `n` modulo `m`. -/
theorem intervalRep_modEq (m n : ℕ) : intervalRep m n ≡ n [MOD m] := by
  rw [intervalRep]
  split_ifs with h
  · exact (Nat.modEq_zero_iff_dvd.mpr dvd_rfl).trans (h ▸ Nat.mod_modEq n m)
  · exact Nat.mod_modEq n m

/-- Two elements of `[1, m]` that are congruent modulo `m` are equal. -/
private theorem eq_of_modEq_of_mem_Icc {m a b : ℕ} (ha : a ∈ Finset.Icc 1 m)
    (hb : b ∈ Finset.Icc 1 m) (h : a ≡ b [MOD m]) : a = b := by
  obtain ⟨ha₁, ha₂⟩ := Finset.mem_Icc.mp ha
  obtain ⟨hb₁, hb₂⟩ := Finset.mem_Icc.mp hb
  apply h.eq_of_abs_lt
  rw [abs_lt]
  constructor <;> omega

/-- **Chinese remainder count.** For coprime positive `m` and `q`, the map sending
`n ∈ [1, m * q]` to its representative modulo `m` in `[1, m]` and its remainder modulo `q` is a
bijection onto `[1, m] × [0, q)`. So the integers of `[1, m * q]` whose pair satisfies a
predicate are as many as the pairs that satisfy it. -/
theorem card_filter_crt {m q : ℕ} (hm : 0 < m) (hq : 0 < q) (hcop : m.Coprime q)
    (ok : ℕ → ℕ → Prop) [DecidableRel ok] :
    ((Finset.Icc 1 (m * q)).filter (fun n => ok (intervalRep m n) (n % q))).card =
      ((Finset.Icc 1 m ×ˢ Finset.range q).filter (fun ab => ok ab.1 ab.2)).card := by
  refine Finset.card_nbij (fun n => (intervalRep m n, n % q)) ?_ ?_ ?_
  · intro n hn
    exact Finset.mem_filter.mpr ⟨Finset.mk_mem_product (intervalRep_mem m n hm)
      (Finset.mem_range.mpr (Nat.mod_lt n hq)), (Finset.mem_filter.mp hn).2⟩
  · intro a ha b hb hab
    have hrep : intervalRep m a = intervalRep m b := congrArg Prod.fst hab
    have h₁ : a ≡ b [MOD m] := by
      apply (intervalRep_modEq m a).symm.trans
      rw [hrep]
      exact intervalRep_modEq m b
    have h₂ : a ≡ b [MOD q] := congrArg Prod.snd hab
    exact eq_of_modEq_of_mem_Icc (Finset.mem_filter.mp ha).1 (Finset.mem_filter.mp hb).1
      ((Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨h₁, h₂⟩)
  · rintro ⟨a, b⟩ hab
    obtain ⟨ha, hb⟩ := Finset.mem_product.mp (Finset.mem_filter.mp hab).1
    let c := Nat.chineseRemainder hcop a b
    let n := intervalRep (m * q) c
    have hn := intervalRep_modEq (m * q) c
    have hna : intervalRep m n = a := eq_of_modEq_of_mem_Icc (intervalRep_mem m n hm) ha
      ((intervalRep_modEq m n).trans ((hn.of_mul_right q).trans c.prop.1))
    have hnb : n % q = b := calc
      n % q = b % q := (hn.of_mul_left m).trans c.prop.2
      _ = b := Nat.mod_eq_of_lt (Finset.mem_range.mp hb)
    refine ⟨n, Finset.mem_filter.mpr ⟨intervalRep_mem (m * q) c (Nat.mul_pos hm hq), ?_⟩,
      Prod.ext hna hnb⟩
    simpa only [hna, hnb] using (Finset.mem_filter.mp hab).2

/-- The number of classes an integer hits depends only on its residue modulo the product of
the moduli. -/
theorem residueHitCount_modEq {k : ℕ} (p r : Fin k → ℕ) {a b : ℕ}
    (hab : a ≡ b [MOD ∏ i, p i]) : residueHitCount p r a = residueHitCount p r b := by
  unfold residueHitCount
  congr 1
  exact Finset.filter_congr (fun i _ => by
    have hi : a % p i = b % p i := hab.of_dvd (Finset.dvd_prod_of_mem p (Finset.mem_univ i))
    rw [hi])

/-- **Extending available integers by one modulus.** Let `hits a` count the classes that `a`
hits, and let the new modulus `q` add one more hit exactly at the remainder `b`. The pairs
`(a, c) ∈ [1, m] × [0, q)` with at most one hit in total are the pairs with `c ≠ b` whose `a` has
at most one hit, and the pairs with `c = b` whose `a` has none. So for `b < q` their number is
`q - 1` times the number of `a ∈ [1, m]` with at most one hit, plus the number with none. -/
private theorem card_available_pairs (m q b : ℕ) (hb : b < q) (hits : ℕ → ℕ) :
    ((Finset.Icc 1 m ×ˢ Finset.range q).filter
      (fun ab => hits ab.1 + (if ab.2 = b then 1 else 0) ≤ 1)).card =
    (q - 1) * ((Finset.Icc 1 m).filter (fun a => hits a ≤ 1)).card +
      ((Finset.Icc 1 m).filter (fun a => hits a = 0)).card := by
  let available := (Finset.Icc 1 m).filter (fun a => hits a ≤ 1)
  let free := (Finset.Icc 1 m).filter (fun a => hits a = 0)
  let other := (Finset.range q).erase b
  have hsplit : ((Finset.Icc 1 m ×ˢ Finset.range q).filter
      (fun ab => hits ab.1 + (if ab.2 = b then 1 else 0) ≤ 1)) =
      (available ×ˢ other) ∪ (free ×ˢ {b}) := by
    ext ⟨x, y⟩
    by_cases hy : y = b
    · subst y
      simp [available, free, other, Finset.mem_range.mpr hb]
    · simp [available, free, other, hy, Ne.symm hy, and_left_comm, and_comm]
  have hd : Disjoint (available ×ˢ other) (free ×ˢ {b}) := by
    rw [Finset.disjoint_left]
    intro ab ha hb'
    have hne := (Finset.mem_erase.mp (Finset.mem_product.mp ha).2).1
    exact hne (Finset.mem_singleton.mp (Finset.mem_product.mp hb').2)
  rw [hsplit, Finset.card_union_of_disjoint hd, Finset.card_product, Finset.card_product,
    Finset.card_singleton, mul_one, mul_comm available.card]
  simp [available, free, other, Finset.card_erase_of_mem (Finset.mem_range.mpr hb)]

/-- **Recurrence for the number of available integers.** Let the product of the first `k` moduli and
the last modulus `q = p k` be positive and coprime. Among the integers from `1` to the product of
the moduli, the available ones hit at most one of the chosen classes, and the free ones hit none.
The number of available integers for all `k + 1` moduli is `q - 1` times the number for the first
`k`, plus the number of free integers for the first `k`. -/
theorem availableCount_succ {k : ℕ} (p : Fin (k + 1) → ℕ) (r : Fin (k + 1) → ℕ)
    (hP : 0 < ∏ i, p (Fin.castSucc i)) (hq : 0 < p (Fin.last k))
    (hcop : (∏ i, p (Fin.castSucc i)).Coprime (p (Fin.last k))) :
    availableCount p r =
      (p (Fin.last k) - 1) * availableCount (p ∘ Fin.castSucc) (r ∘ Fin.castSucc) +
        freeCount (p ∘ Fin.castSucc) (r ∘ Fin.castSucc) := by
  let P := ∏ i, p (Fin.castSucc i)
  let q := p (Fin.last k)
  let hits := residueHitCount (p ∘ Fin.castSucc) (r ∘ Fin.castSucc)
  have hprod : ∏ i, p i = P * q := Fin.prod_univ_castSucc _
  have hsplit (n : ℕ) : residueHitCount p r n =
      hits (intervalRep P n) + (if n % q = r (Fin.last k) % q then 1 else 0) := by
    have hrep : hits (intervalRep P n) = hits n :=
      residueHitCount_modEq _ _ (intervalRep_modEq P n)
    rw [hrep]
    dsimp only [hits, residueHitCount]
    rw [Finset.card_filter, Finset.card_filter, Fin.sum_univ_castSucc]
    rfl
  simpa only [availableCount, freeCount, hprod, hsplit, q, P, hits,
    Function.comp_apply] using
    (card_filter_crt hP hq hcop
      (fun a b => hits a + (if b = r (Fin.last k) % q then 1 else 0) ≤ 1)).trans
    (card_available_pairs P q (r (Fin.last k) % q) (Nat.mod_lt _ hq) hits)

end MathlibExt.NumberTheory.CountingAppearancesProgressionsWanted
