/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Compute
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Gram
public import MathlibExt.NumberTheory.QuadraticForms.FifteenTheorem.Interface
import Mathlib.Tactic.Positivity

/-!
# Certificates of universality for quaternary escalators

Bhargava's method proves that a quaternary form `G` represents a positive integer `m` from a
ternary sublattice: integer vectors `u₁, u₂, u₃, w` with Gram matrix `blockdiag(T, d)` give
`evalQ G (x₁ u₁ + x₂ u₂ + x₃ u₃ + c w) = evalQ T x + d c²`, so `G` represents `N + d c²` whenever
the ternary form `T` represents `N`. If `T` represents every positive integer outside an exceptional
set `InExc p k bad`, a computation modulo a power of `p` shows that every large `m` not divisible
by `p²` has some `m - d c²` outside that set; smaller `m` are checked one by one, and multiples
of `p²` follow by scaling.

This file defines the Boolean checker `certOK` of such a certificate and proves it sound
(`reps_of_certOK`). The checker works on lists of integers, so `decide +kernel` evaluates it.

## References

* M. Bhargava, *On the Conway–Schneeberger fifteen theorem*, in *Quadratic forms and their
  applications* (Dublin, 1999), Contemp. Math. 272, Amer. Math. Soc., 2000, 27–37.
-/

@[expose] public section

namespace MathlibExt.NumberTheory.FifteenTheorem.Quaternary

open Matrix

/-! ### The Gram identity -/

/-- The entry `(i, j)` of `Bᵀ G B` for `4 × 4` lists `G` and `B`: the inner product under `G`
of columns `i` and `j` of `B`. -/
def gramEntry (G B : List (List ℤ)) (i j : ℕ) : ℤ :=
  bilR 4 (entL G) (fun a => entL B a i) (fun a => entL B a j)

lemma gramEntry_eq (G B : List (List ℤ)) (i j : Fin 4) :
    ((ofList 4 B)ᵀ * ofList 4 G * ofList 4 B) i j = gramEntry G B i j := by
  have hB : ofList 4 B = colMat fun (i a : Fin 4) => entL B a i := rfl
  rw [hB, ← gram_eq]
  exact (bilR_eq 4 (entL G) (fun a => entL B a i) (fun a => entL B a j)).symm

/-- The Gram matrix of the columns of `B` under `G` is `blockdiag(T, d)`. -/
def gramOK (G B T : List (List ℤ)) (d : ℕ) : Bool :=
  (List.range 4).all fun i => (List.range 4).all fun j =>
    gramEntry G B i j == if i = 3 ∧ j = 3 then (d : ℤ) else if i = 3 ∨ j = 3 then 0
      else entL T i j

lemma reps_add_of_gramOK {G B T : List (List ℤ)} {d : ℕ} (h : gramOK G B T d = true)
    {N : ℕ} (hN : Represents (ofList 3 T) N) (c : ℕ) :
    Represents (ofList 4 G) ↑(N + d * c ^ 2) := by
  have hg : ∀ i j : Fin 4, ((ofList 4 B)ᵀ * ofList 4 G * ofList 4 B) i j =
      if (i : ℕ) = 3 ∧ (j : ℕ) = 3 then (d : ℤ) else if (i : ℕ) = 3 ∨ (j : ℕ) = 3 then 0
        else entL T i j := by
    intro i j
    rw [gramEntry_eq]
    simp only [gramOK, List.all_eq_true, List.mem_range, beq_iff_eq] at h
    exact h i i.isLt j j.isLt
  have hM : (ofList 4 B)ᵀ * ofList 4 G * ofList 4 B = blockDiag1 (ofList 3 T) d := by
    refine eq_blockDiag1 (fun i j => ?_) (fun i => ?_) (fun j => ?_) ?_ <;> rw [hg]
    · fin_cases i <;> fin_cases j <;> rfl
    · fin_cases i <;> rfl
    · fin_cases j <;> rfl
    · rfl
  have h' := Represents.blockDiag1 hN (d : ℤ) (c : ℤ)
  rw [← hM] at h'
  push_cast
  exact Represents.of_transpose_mul_mul h'

/-! ### Certified non-membership in the exceptional sets -/

lemma not_inExc_mul_sq {p k : ℕ} {bad : List ℕ} (hp : 0 < p) {N : ℕ}
    (h : ¬ InExc p k bad N) : ¬ InExc p k bad (p ^ 2 * N) := by
  rintro ⟨a, c, hN, hc, hbad⟩
  cases a with
  | zero => exact hc ⟨N, by simpa using hN.symm⟩
  | succ a =>
    refine h ⟨a, c, ?_, hc, hbad⟩
    have hp2 : 0 < p ^ 2 := by positivity
    rw [show 2 * (a + 1) = 2 + 2 * a by ring, pow_add, mul_assoc] at hN
    exact Nat.eq_of_mul_eq_mul_left hp2 hN

/-- Final test of `stripOK`: `p²` does not divide `r`, and `r mod p ^ k` is not a bad
residue. -/
def finalOK (p k : ℕ) (bad : List ℕ) (b r : ℕ) : Bool :=
  decide (2 ≤ b) && decide (k ≤ b) && r % (p * p) != 0 && !(bad.contains (r % p ^ k))

/-- `stripOK p k bad b r` certifies that no `N ≡ r (mod p ^ b)` lies in `InExc p k bad`:
strip factors `p²` from `r` while at least two of the `b` known `p`-adic digits remain, then
test the residue. -/
def stripOK (p k : ℕ) (bad : List ℕ) : ℕ → ℕ → Bool
  | b + 2, r => if r % (p * p) = 0 then stripOK p k bad b (r / (p * p))
      else finalOK p k bad (b + 2) r
  | b, r => finalOK p k bad b r

lemma not_inExc_of_finalOK {p k b r N : ℕ} {bad : List ℕ} (h : finalOK p k bad b r = true)
    (hN : N % p ^ b = r) : ¬ InExc p k bad N := by
  simp only [finalOK, Bool.and_eq_true, decide_eq_true_eq, bne_iff_ne, ne_eq,
    Bool.not_eq_true'] at h
  obtain ⟨⟨⟨hb, hkb⟩, hr⟩, hbad⟩ := h
  have hbad' : r % p ^ k ∉ bad := fun hm => by
    rw [List.contains_iff_mem.mpr hm] at hbad
    exact Bool.noConfusion hbad
  have hdiv : p * p ∣ p ^ b := ⟨p ^ (b - 2), by rw [← pow_two, ← pow_add]; congr 1; omega⟩
  rintro ⟨a, c, rfl, hc, hcbad⟩
  have hNr : p ^ (2 * a) * c % (p * p) = r % (p * p) := by rw [← hN, Nat.mod_mod_of_dvd _ hdiv]
  cases a with
  | zero =>
    simp only [mul_zero, pow_zero, one_mul] at hN
    rw [← hN, Nat.mod_mod_of_dvd _ (pow_dvd_pow p hkb)] at hbad'
    exact hbad' hcbad
  | succ a =>
    refine hr ?_
    rw [← hNr]
    exact Nat.mod_eq_zero_of_dvd (Dvd.dvd.mul_right ⟨p ^ (2 * a), by ring⟩ c)

lemma not_inExc_of_stripOK {p k : ℕ} {bad : List ℕ} (hp : 0 < p) (b : ℕ) :
    ∀ r N : ℕ, stripOK p k bad b r = true → N % p ^ b = r → ¬ InExc p k bad N := by
  induction b using Nat.strong_induction_on with
  | _ b ih =>
  intro r N h hN
  obtain _ | _ | b := b
  · exact not_inExc_of_finalOK h hN
  · exact not_inExc_of_finalOK h hN
  · simp only [stripOK] at h
    split_ifs at h with hr
    · have hpp : 0 < p * p := Nat.mul_pos hp hp
      have hpow : p ^ (b + 2) = p * p * p ^ b := by ring
      have hdiv : p * p ∣ N := by
        rw [Nat.dvd_iff_mod_eq_zero, ← Nat.mod_mod_of_dvd N ⟨p ^ b, hpow⟩, hN, hr]
      obtain ⟨N', rfl⟩ := hdiv
      have hr' : r / (p * p) = N' % p ^ b := by
        rw [← hN, hpow, Nat.mul_mod_mul_left, Nat.mul_div_cancel_left _ hpp]
      have := ih b (by omega) _ N' h hr'.symm
      rw [← pow_two]
      exact not_inExc_mul_sq hp this
    · exact not_inExc_of_finalOK h hN

/-- `N` is `0` or certifiably outside `InExc p k bad`, using `N < p ^ b`. -/
def notExcOK (p k : ℕ) (bad : List ℕ) (b N : ℕ) : Bool :=
  N == 0 || decide (N < p ^ b) && stripOK p k bad b N

lemma reps_of_notExcOK {T : Matrix (Fin 3) (Fin 3) ℤ} {p k : ℕ} {bad : List ℕ} (hp : 2 ≤ p)
    (hT : ∀ n : ℕ, 0 < n → ¬ InExc p k bad n → Represents T n) {b N : ℕ}
    (h : notExcOK p k bad b N = true) : Represents T N := by
  simp only [notExcOK, Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with rfl | ⟨hlt, h⟩
  · exact reps_zero T
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · exact reps_zero T
  exact hT N hN (not_inExc_of_stripOK (by omega) _ N N h (Nat.mod_eq_of_lt hlt))

/-! ### Large integers: the coverage table -/

lemma sub_mod_eq {n D M : ℕ} (hD : D ≤ n) (hM : 0 < M) :
    (n - D) % M = (n % M + (M - D % M)) % M := by
  have h1 : D % M < M := Nat.mod_lt _ hM
  refine Nat.ModEq.add_right_cancel' (D % M) ?_
  calc n - D + D % M ≡ n - D + D [MOD M] := Nat.ModEq.add_left _ (Nat.mod_modEq D M)
    _ = n := by omega
    _ ≡ n % M [MOD M] := (Nat.mod_modEq n M).symm
    _ ≡ n % M + M [MOD M] := Nat.add_modEq_right.symm
    _ = n % M + (M - D % M) + D % M := by omega

/-- For every residue `r` modulo `p ^ e` not divisible by `p²`, some `c ≤ K` makes `r - d c²`
certifiably outside `InExc p k bad`. -/
def coverOK (p e k : ℕ) (bad : List ℕ) (d K : ℕ) : Bool :=
  decide (2 ≤ p) && decide (2 ≤ e) && (List.range (p ^ e)).all fun r =>
    r % (p * p) == 0 || (List.range (K + 1)).any fun c =>
      stripOK p k bad e ((r + (p ^ e - d * c * c % p ^ e)) % p ^ e)

lemma exists_of_coverOK {p e k : ℕ} {bad : List ℕ} {d K : ℕ} (h : coverOK p e k bad d K = true)
    {n : ℕ} (hn : d * K * K ≤ n) (hpn : ¬ p * p ∣ n) :
    ∃ c, d * c * c ≤ n ∧ ¬ InExc p k bad (n - d * c * c) := by
  simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    Bool.or_eq_true, beq_iff_eq, List.any_eq_true] at h
  obtain ⟨⟨hp, he⟩, hall⟩ := h
  have hM : 0 < p ^ e := by positivity
  have hdiv : p * p ∣ p ^ e := ⟨p ^ (e - 2), by rw [← pow_two, ← pow_add]; congr 1; omega⟩
  rcases hall (n % p ^ e) (Nat.mod_lt _ hM) with hr | ⟨c, hc, hs⟩
  · rw [Nat.mod_mod_of_dvd _ hdiv] at hr
    exact absurd (Nat.dvd_of_mod_eq_zero hr) hpn
  have hcK : d * c * c ≤ n :=
    le_trans (Nat.mul_le_mul (Nat.mul_le_mul_left d (by omega)) (by omega)) hn
  exact ⟨c, hcK, not_inExc_of_stripOK (by omega) e _ _ hs (sub_mod_eq hcK hM)⟩

/-! ### Small integers and witnesses -/

/-- Every `m < n₀` other than `0` and `t` is a multiple of `q²` (`q = 2, 3, 5`) with
`m / q² ≠ t`, has some `c ≤ S` with `m - d c²` certifiably outside `InExc p k bad` (with `b`
digits in base `p`), or is among the integers `wits` with known representations. -/
def smallOK (p k : ℕ) (bad : List ℕ) (d S b n₀ t : ℕ) (wits : List ℕ) : Bool :=
  (List.range n₀).all fun m => m == 0 || m == t ||
    [2, 3, 5].any (fun q => m % (q * q) == 0 && m / (q * q) != t) ||
    (List.range (S + 1)).any (fun c => decide (d * c * c ≤ m) && notExcOK p k bad b (m - d * c * c))
    || wits.contains m

/-- Each pair `(m, v)` in `W` has `evalQ G v = m`. -/
def witOK (G : List (List ℤ)) (W : List (ℕ × List ℤ)) : Bool :=
  W.all fun w => qfList 4 G w.2 == w.1

lemma reps_of_witOK {G : List (List ℤ)} {W : List (ℕ × List ℤ)} (h : witOK G W = true)
    {m : ℕ} (hm : (W.map Prod.fst).contains m = true) : Represents (ofList 4 G) m := by
  simp only [List.contains_iff_mem, List.mem_map] at hm
  obtain ⟨w, hw, rfl⟩ := hm
  simp only [witOK, List.all_eq_true, beq_iff_eq] at h
  exact ⟨fun i => w.2.getD i 0, by rw [evalQ_ofList_getD, h w hw]⟩

/-! ### Certificates -/

/-- A universality certificate for the quaternary form with Gram rows `G`, with the possible
exception of `t` (`t = 0` for none): the columns of `B` span `T ⊥ ⟨d⟩`, the coverage table holds
from `n₀ ≥ d K²` on, the integers below `n₀` are checked, and `p² t` is handled. -/
def certOK (G B T : List (List ℤ)) (p e k : ℕ) (bad : List ℕ) (d K S b n₀ t : ℕ)
    (W : List (ℕ × List ℤ)) : Bool :=
  gramOK G B T d && coverOK p e k bad d K && decide (d * K * K ≤ n₀) &&
    smallOK p k bad d S b n₀ t (W.map Prod.fst) && witOK G W &&
    (t == 0 || (W.map Prod.fst).contains (p * p * t) || decide (p * p * t < n₀))

lemma Represents.mul_sq_nat {k : ℕ} {G : Matrix (Fin k) (Fin k) ℤ} {m : ℕ} (h : Represents G m)
    (q : ℕ) : Represents G ↑(q * q * m) := by
  have := Represents.sq_mul h q
  push_cast
  convert this using 1
  ring

/-- Soundness of `certOK`: the form represents every positive integer other than `t`. -/
theorem reps_of_certOK {G B T : List (List ℤ)} {p e k : ℕ} {bad : List ℕ} {d K S b n₀ t : ℕ}
    {W : List (ℕ × List ℤ)} (hT : ∀ n : ℕ, 0 < n → ¬ InExc p k bad n → Represents (ofList 3 T) n)
    (h : certOK G B T p e k bad d K S b n₀ t W = true) :
    ∀ m : ℕ, 0 < m → m ≠ t → Represents (ofList 4 G) m := by
  simp only [certOK, Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨hgram, hcov⟩, hn₀⟩, hsmall⟩, hwit⟩, ht⟩ := h
  have hp : 2 ≤ p := by
    simp only [coverOK, Bool.and_eq_true, decide_eq_true_eq] at hcov
    exact hcov.1.1
  have key : ∀ m c : ℕ, d * c * c ≤ m → Represents (ofList 3 T) ↑(m - d * c * c) →
      Represents (ofList 4 G) m := by
    intro m c hc hN
    have := reps_add_of_gramOK hgram hN c
    rwa [show d * c ^ 2 = d * c * c by ring, Nat.sub_add_cancel hc] at this
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
  intro hm hmt
  by_cases hlt : m < n₀
  · simp only [smallOK, List.all_eq_true, List.mem_range, Bool.or_eq_true, beq_iff_eq,
      List.any_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq, List.mem_cons, List.not_mem_nil,
      decide_eq_true_eq] at hsmall
    rcases hsmall m hlt with (((rfl | rfl) | ⟨q, hq, hqm, hqt⟩) | ⟨c, -, hc, hN⟩) | hw
    · omega
    · exact absurd rfl hmt
    · have hq2 : 2 ≤ q := by rcases hq with rfl | rfl | rfl | h <;> simp_all
      have hqq : 4 ≤ q * q := Nat.mul_le_mul hq2 hq2
      obtain ⟨m', rfl⟩ := Nat.dvd_of_mod_eq_zero hqm
      have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
      rw [Nat.mul_div_cancel_left _ (by omega)] at hqt
      exact Represents.mul_sq_nat (ih m' (by nlinarith) hm' hqt) q
    · exact key m c hc (reps_of_notExcOK hp hT hN)
    · exact reps_of_witOK hwit hw
  · rw [not_lt] at hlt
    by_cases hpm : p * p ∣ m
    · obtain ⟨m', rfl⟩ := hpm
      have hm' : 0 < m' := Nat.pos_of_mul_pos_left hm
      have hpp : 4 ≤ p * p := Nat.mul_le_mul hp hp
      by_cases hm't : m' = t
      · subst hm't
        rcases ht with (ht | ht) | ht
        · omega
        · exact reps_of_witOK hwit ht
        · omega
      · exact Represents.mul_sq_nat (ih m' (by nlinarith) hm' hm't) p
    · obtain ⟨c, hc, hN⟩ := exists_of_coverOK hcov (le_trans hn₀ hlt) hpm
      refine key m c hc ?_
      rcases Nat.eq_zero_or_pos (m - d * c * c) with h0 | h0
      · rw [h0]
        exact reps_zero _
      · exact hT _ h0 hN

/-- Escalator `j` represents every positive integer, except the integer `exceptional4` records
for it, if any. -/
def ClassOK (j : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → (∀ e ∈ exceptional4, e.1 = j → m ≠ e.2) →
    Represents (ofList 4 (escalators4.getD j [])) m

end MathlibExt.NumberTheory.FifteenTheorem.Quaternary
