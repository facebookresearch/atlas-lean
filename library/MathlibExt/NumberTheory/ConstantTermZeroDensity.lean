/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Data.Set.Density
public import MathlibExt.NumberTheory.LaurentCartierCongruence
import MathlibExt.NumberTheory.ConstantTermLinearRepresentationStep
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Nat.Count
import Mathlib.Data.Nat.Log
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Density-one zeros and recurrence of constant terms modulo prime powers

If a prime divides the constant term of some power of a Laurent polynomial `P` with integer
coefficients, the zeros of the constant terms of `P ^ n * Q` modulo that prime have density one
for every Laurent polynomial `Q` with integer coefficients. The residue sequence has arbitrarily
long zero runs and is uniformly recurrent only if it is zero. If the constant term of some
positive power of `P` is nonzero modulo `p`, the constant terms of `P ^ n * Q` are recurrent
modulo `p ^ a` for every positive `a`: each finite block occurs again at a positive shift.

For a prime `p` and natural number `a`, suppose that the `p`-th power of an integer Laurent
polynomial `Pt` agrees with its exponent dilation by `p` coefficientwise modulo `p ^ a`.
If `p` divides the constant term of some power of `Pt`, then the zeros of the constant terms
of `Pt ^ n * Q` modulo `p ^ a` have density one for every integer Laurent polynomial `Q`.

## References

* Nadav Kohen, *A Linear Representation for Constant Term Sequences mod $p^a$ with Applications
  to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2, Lemma 3 (p. 4),
  Theorem 14 (p. 9), Proposition 15 (p. 10), Definition 18 and Proposition 19 (p. 11),
  Lemma 24 (p. 13), Lemmas 30 and 31 (pp. 14–15), and Proposition 35 (p. 16).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf
* Eric S. Rowland and Doron Zeilberger, *A case study in meta-automation: automatic generation
  of congruence automata for combinatorial sequences*, Journal of Difference Equations and
  Applications 20 (2014), 973–988. The prime-modulus Cartier congruence used here is Kohen's
  formulation of the Rowland–Zeilberger step.
-/

namespace MetaMathlibExt

@[expose] public section

/-- **Occurrence of a sequence factor at a position.** Let $s = (s_n)_{n \ge 0}$ be a sequence and
let $i$, $\ell$ and $i'$ be natural numbers. The factor of $s$ of length $\ell$ starting at
position $i$ occurs at position $i'$ when $s_{i'+t} = s_{i+t}$ for every natural number $t < \ell$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 1. -/
public def SeqFactorOccursAt {α : Type*} (s : ℕ → α) (i ℓ i' : ℕ) : Prop :=
  ∀ t < ℓ, s (i' + t) = s (i + t)

/-- **Uniformly recurrent sequence.** A sequence $s : \mathbb{N} \to \alpha$ is uniformly
recurrent if for every factor $w$ there is a constant $C_w$ such that every occurrence of $w$ is
followed by another occurrence at distance at most $C_w$: for all $i, \ell \in \mathbb{N}$ there
is $C \in \mathbb{N}$ such that for every $i'$ with $s(i' + t) = s(i + t)$ for all $t < \ell$,
there is $j$ with $0 < j \le C$ and $s(i' + j + t) = s(i + t)$ for all $t < \ell$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 1. -/
public def IsUniformlyRecurrentSeq {α : Type*} (s : ℕ → α) : Prop :=
  ∀ i ℓ : ℕ, ∃ C, ∀ i', SeqFactorOccursAt s i ℓ i' →
    ∃ j, 0 < j ∧ j ≤ C ∧ SeqFactorOccursAt s i ℓ (i' + j)

/-- **Occurrence as equality of finite blocks.** For a sequence with values in `α`, a factor
of length `ℓ` at `i` occurs at `i'` exactly when the two blocks indexed by `Fin ℓ` agree. -/
public theorem seqFactorOccursAt_iff {α : Type*} {s : ℕ → α} {i ℓ i' : ℕ} :
    SeqFactorOccursAt s i ℓ i' ↔
      (fun t : Fin ℓ => s (i' + (t : ℕ))) = fun t : Fin ℓ => s (i + (t : ℕ)) := by
  exact ⟨fun h => funext fun t => h t t.isLt, fun h t ht => congrFun h ⟨t, ht⟩⟩

/-- **Constant sequences are uniformly recurrent.** For any value `a`, every occurrence of
any factor of the constant sequence with value `a` occurs again one position later. -/
public theorem isUniformlyRecurrentSeq_const {α : Type*} (a : α) :
    IsUniformlyRecurrentSeq (fun _ => a) := by
  intro i ℓ
  exact ⟨1, fun _ _ => ⟨1, Nat.one_pos, le_rfl, seqFactorOccursAt_iff.mpr rfl⟩⟩

/-- **Recurrent sequence.** A sequence $s : \mathbb{N} \to \alpha$ is recurrent if every
occurrence of a factor is followed by a later occurrence: for all $i, \ell \in \mathbb{N}$ there
is $j > 0$ such that $s(i + j + t) = s(i + t)$ for every $t < \ell$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definition 18 (p. 11). -/
public def IsRecurrentSeq {α : Type*} (s : ℕ → α) : Prop :=
  ∀ i ℓ : ℕ, ∃ j, 0 < j ∧ SeqFactorOccursAt s i ℓ (i + j)

/-- **A recurrent sequence repeats each value at a later index.** Given a recurrent sequence
`s` with values in any type and an index `i`, there is a positive shift `j` with `s (i + j) = s i`.
-/
public theorem IsRecurrentSeq.exists_pos_shift_eq {α : Type*} {s : ℕ → α}
    (h : IsRecurrentSeq s) (i : ℕ) : ∃ j > 0, s (i + j) = s i := by
  obtain ⟨j, hj, hocc⟩ := h i 1
  exact ⟨j, hj, by simpa only [Nat.add_zero] using hocc 0 Nat.zero_lt_one⟩

/-- **Uniformly recurrent sequences are recurrent.** Every uniformly recurrent sequence
$s : \mathbb{N} \to \alpha$, with values in any type $\alpha$, is recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Definitions 1 and 18. -/
public theorem IsUniformlyRecurrentSeq.isRecurrentSeq {α : Type*} {s : ℕ → α}
    (h : IsUniformlyRecurrentSeq s) : IsRecurrentSeq s := by
  intro i ℓ
  obtain ⟨C, hC⟩ := h i ℓ
  obtain ⟨j, hj, -, hocc⟩ := hC i fun _ _ => rfl
  exact ⟨j, hj, hocc⟩

open AddMonoidAlgebra

-- The one-digit congruence, with the modulus and the base kept separate.
private def CartierStep {r : ℕ} (p : ℕ) (M : ℤ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) : Prop :=
  ∀ (R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (n k : ℕ),
    (P ^ (p * n + k) * R).coeff 0 ≡ (P ^ n * laurentCartier p (P ^ k * R)).coeff 0 [ZMOD M]

-- Reading enough zeros leaves only the constant term of the right factor.
private theorem split_constantTerm {r p : ℕ} {M : ℤ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hstep : CartierStep p M P)
    (R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (s n : ℕ) (hR : laurentDeg R < p ^ s) :
    (P ^ (p ^ s * n) * R).coeff 0 ≡ (P ^ n).coeff 0 * R.coeff 0 [ZMOD M] := by
  classical
  induction s generalizing R with
  | zero =>
    have hsingle : R = single 0 (R.coeff 0) := by
      ext j
      by_cases hj : j = 0
      · simp [hj]
      · have hzero : R.coeff j = 0 := by
          by_contra h
          apply hj
          funext i
          have hi := (laurentDeg_le_iff R _).1 le_rfl j (Finsupp.mem_support_iff.mpr h) i
          have : (j i).natAbs = 0 := by simpa using (show (j i).natAbs < 1 from hi.trans_lt hR)
          simpa using this
        simp [hj, hzero]
    rw [pow_zero, one_mul, hsingle, coeff_mul_single_zero, coeff_single, Finsupp.single_eq_same]
  | succ s ih =>
    have hdeg : laurentDeg (laurentCartier p R) < p ^ s := by
      have hpos := pow_pos hp.pos s
      suffices laurentDeg (laurentCartier p R) ≤ p ^ s - 1 by omega
      apply (laurentDeg_le_iff _ _).2
      intro j hj i
      rw [Finsupp.mem_support_iff, coeff_laurentCartier hp.ne_zero,
        ← Finsupp.mem_support_iff] at hj
      have hi := (laurentDeg_le_iff R _).1 le_rfl _ hj i
      simp only [Pi.smul_apply, nsmul_eq_mul, Int.natAbs_mul, Int.natAbs_natCast] at hi
      have : (j i).natAbs < p ^ s := by
        apply Nat.lt_of_mul_lt_mul_left (a := p)
        rw [← pow_succ']
        omega
      omega
    have hstep := hstep R (p ^ s * n) 0
    simp only [Nat.add_zero, pow_zero, one_mul] at hstep
    rw [pow_succ', Nat.mul_assoc]
    exact hstep.trans (by simpa [coeff_laurentCartier hp.ne_zero] using ih _ hdeg)

/-- **Constant-term congruence for separated factors.** Let $p$ be a prime and $P,R$ Laurent
polynomials in $r$ variables over $\mathbb{Z}$. For natural numbers $s,n$, suppose that the
largest absolute exponent of a variable in any monomial of $R$ is less than $p^s$, taking
this maximum to be zero when there are no exponents (in particular when $R = 0$ or $r = 0$).
Then the constant term of $P^{p^s n}R$ is the product of the constant terms of $P^n$ and $R$
modulo $p$. -/
public theorem constantTerm_pow_mul_modEq_of_laurentDeg_lt {r p : ℕ} (hp : p.Prime)
    (P R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (s n : ℕ) (hR : laurentDeg R < p ^ s) :
    (P ^ (p ^ s * n) * R).coeff 0 ≡ (P ^ n).coeff 0 * R.coeff 0 [ZMOD p] :=
  split_constantTerm hp P (constantTerm_pow_mul_modEq_laurentCartier hp P) R s n hR

namespace constantTerm_zero_density_mod_prime

-- Read the low digits first. The bound on the Laurent degree is independent of their number.
private theorem read_suffix {r p : ℕ} {M : ℤ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hstep : CartierStep p M P)
    {m : ℕ} (hP : laurentDeg P - 1 ≤ m) (k t : ℕ) (ht : t < p ^ k)
    (R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hR : laurentDeg R ≤ m) :
    ∃ S : AddMonoidAlgebra ℤ (Fin r → ℤ), laurentDeg S ≤ m ∧
      ∀ n, (P ^ (p ^ k * n + t) * R).coeff 0 ≡ (P ^ n * S).coeff 0 [ZMOD M] := by
  induction k generalizing R t with
  | zero =>
    have : t = 0 := by simpa using ht
    exact ⟨R, hR, fun n => by simp [this]⟩
  | succ k ih =>
    let d := t % p
    have hd : d < p := Nat.mod_lt _ hp.pos
    let S := laurentCartier p (P ^ d * R)
    have hS : laurentDeg S ≤ m :=
      (laurentDeg_foldl_laurentCartier_le hp P R [d] (by simpa using hd)).trans
        (max_le hP hR)
    obtain ⟨T, hT, hseq⟩ := ih (t / p) ((Nat.div_lt_iff_lt_mul hp.pos).2
      (by simpa [pow_succ] using ht)) S hS
    refine ⟨T, hT, fun n => ?_⟩
    have he : p ^ (k + 1) * n + t = p * (p ^ k * n + t / p) + d := by
      rw [pow_succ', Nat.mul_assoc, Nat.mul_add, Nat.add_assoc, Nat.mul_comm p (t / p)]
      exact congrArg (_ + ·) (Nat.div_add_mod' t p).symm
    rw [he]
    exact (hstep R _ d).trans (hseq n)

-- In base B, one digit forces the residue to vanish for every prefix and suffix.
private theorem exists_zero_digit {r p : ℕ} {M : ℤ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hstep : CartierStep p M P)
    {w : ℕ} (hw : M ∣ (P ^ w).coeff 0) :
    ∃ B d : ℕ, 1 < B ∧ d < B ∧ ∀ k h t : ℕ, t < B ^ k →
      M ∣ (P ^ ((B * h + d) * B ^ k + t) * Q).coeff 0 := by
  let m := max (laurentDeg P - 1) (laurentDeg Q)
  let s := max (max m (laurentDeg (P ^ w))) (max w 1)
  let a := p ^ s
  have hs : s < a := Nat.lt_pow_self hp.one_lt
  have hm : m < a := lt_of_le_of_lt (by dsimp [s]; omega) hs
  have hdeg : laurentDeg (P ^ w) < a := lt_of_le_of_lt (by dsimp [s]; omega) hs
  have hw' : w < a := lt_of_le_of_lt (by dsimp [s]; omega) hs
  have ha : 1 < a := lt_of_le_of_lt (by dsimp [s]; omega) hs
  refine ⟨a * a, a * w, by nlinarith, Nat.mul_lt_mul_of_pos_left hw' (by omega), ?_⟩
  intro k h t ht
  have hpow : (a * a) ^ k = p ^ ((s + s) * k) := by rw [pow_mul, pow_add]
  rw [hpow] at ht ⊢
  obtain ⟨R, hR, hread⟩ := read_suffix hp P hstep (m := m) (le_max_left _ _) _ t ht Q
    (le_max_right _ _)
  rw [Nat.mul_comm (a * a * h + a * w)]
  apply (hread _).dvd_iff.mpr
  rw [show a * a * h + a * w = a * (a * h + w) by ring]
  apply (split_constantTerm hp P hstep R s _ (hR.trans_lt hm)).dvd_iff.mpr
  apply dvd_mul_of_dvd_left
  rw [pow_add]
  apply (split_constantTerm hp P hstep (P ^ w) s h hdeg).dvd_iff.mpr
  exact dvd_mul_of_dvd_right hw _

-- Copies of the witness separated by zeros multiply their constant terms modulo `p ^ a`.
private theorem exists_dvd_prime_pow {r p a : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hstep : CartierStep p ((p : ℤ) ^ a) P)
    {w : ℕ} (hw : (p : ℤ) ∣ (P ^ w).coeff 0) : ∃ n, (p : ℤ) ^ a ∣ (P ^ n).coeff 0 := by
  let s := laurentDeg (P ^ w)
  have hsep : laurentDeg (P ^ w) < p ^ s := Nat.lt_pow_self hp.one_lt
  let u : ℕ → ℕ := Nat.rec 0 fun _ n => p ^ s * n + w
  have hpow (j : ℕ) : (P ^ u j).coeff 0 ≡ ((P ^ w).coeff 0) ^ j [ZMOD (p : ℤ) ^ a] := by
    induction j with
    | zero => simp [u]
    | succ j ih =>
      change (P ^ (p ^ s * u j + w)).coeff 0 ≡
        ((P ^ w).coeff 0) ^ (j + 1) [ZMOD (p : ℤ) ^ a]
      rw [pow_add, pow_succ]
      exact (split_constantTerm hp P hstep (P ^ w) s (u j) hsep).trans
        (ih.mul (Int.ModEq.refl _))
  exact ⟨u a, (hpow a).dvd_iff.mpr (pow_dvd_pow_of_dvd hw a)⟩

open Finset Filter
open scoped Topology

private theorem count_blocks (f : ℕ → Prop) [DecidablePred f] (a b : ℕ) :
    Nat.count f (a * b) = ∑ j ∈ range a, Nat.count (fun t => f (j * b + t)) b := by
  induction a with
  | zero => simp
  | succ a ih => rw [Nat.succ_mul, Nat.count_add, ih, sum_range_succ]

-- In each aligned interval the distinguished digit eliminates one of the B subintervals.
private theorem count_without_digit {B d : ℕ} (hd : d < B) (S : Set ℕ)
    (hz : ∀ k h t, t < B ^ k → (B * h + d) * B ^ k + t ∈ S) (k : ℕ) :
    open scoped Classical in Nat.count (fun n => n ∉ S) (B ^ k) ≤ (B - 1) ^ k := by
  classical
  let C (k h : ℕ) := Nat.count (fun t => h * B ^ k + t ∉ S) (B ^ k)
  suffices ∀ h, C k h ≤ (B - 1) ^ k by simpa [C] using this 0
  induction k with
  | zero => exact fun h => (Nat.count_le _).trans_eq (by simp)
  | succ k ih =>
    intro h
    have expand : C (k + 1) h = ∑ j ∈ range B, C k (h * B + j) := by
      dsimp only [C]
      rw [pow_succ', count_blocks]
      simp only [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
    have hzero : C k (h * B + d) = 0 := Nat.count_of_forall_not fun t ht =>
      not_not.mpr (by simpa [Nat.mul_comm B h] using hz k h t ht)
    rw [expand, ← sum_erase_add _ _ (mem_range.mpr hd), hzero, add_zero]
    calc
      _ ≤ ∑ _j ∈ (range B).erase d, (B - 1) ^ k := sum_le_sum fun _ _ => ih _
      _ = (B - 1) ^ (k + 1) := by
        simp [card_erase_of_mem (mem_range.mpr hd), pow_succ']

private theorem density_of_zero_digit {B d : ℕ} (hB : 1 < B) (hd : d < B) (S : Set ℕ)
    (hz : ∀ k h t, t < B ^ k → (B * h + d) * B ^ k + t ∈ S) : S.HasDensity 1 := by
  classical
  let c (N : ℕ) := Nat.count (fun n => n ∉ S) N
  let q := ((B - 1 : ℕ) : ℝ) / B
  have hlog : Tendsto (Nat.log B) atTop atTop :=
    tendsto_atTop_atTop.mpr fun k => ⟨B ^ k, fun _ => Nat.le_log_of_pow_le hB⟩
  have hq : q < 1 := by
    apply (div_lt_one (by positivity : 0 < (B : ℝ))).mpr
    exact_mod_cast (show B - 1 < B by omega)
  have hlim : Tendsto (fun N => ((B - 1 : ℕ) : ℝ) * q ^ Nat.log B N) atTop (𝓝 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by dsimp [q]; positivity) hq
      |>.comp hlog).const_mul ((B - 1 : ℕ) : ℝ)
  have hc : Tendsto (fun N => (c N : ℝ) / N) atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
    · exact .of_forall fun N => by positivity
    filter_upwards [eventually_ge_atTop 1] with N hN
    let k := Nat.log B N
    have hcount : c N ≤ (B - 1) ^ (k + 1) :=
      (Nat.count_monotone _ (Nat.lt_pow_of_log_lt hB (Nat.lt_succ_self k)).le).trans
        (count_without_digit hd S hz _)
    have hden : B ^ k ≤ N := Nat.pow_log_le_self _ (by omega)
    calc
      (c N : ℝ) / N ≤ (((B - 1 : ℕ) : ℝ) ^ (k + 1)) / (B : ℝ) ^ k :=
        div_le_div₀ (by positivity) (by exact_mod_cast hcount)
          (by positivity) (by exact_mod_cast hden)
      _ = _ := by rw [pow_succ', mul_div_assoc, ← div_pow]
  have hpart (N : ℕ) : (S ∩ Set.Iio N).ncard + c N = N := by
    have heq : S ∩ Set.Iio N = ↑((range N).filter (· ∈ S)) := by ext; simp [and_comm]
    rw [heq, Set.ncard_coe_finset]
    simpa [c, Nat.count_eq_card_filter_range] using
      ((range N).card_filter_add_card_filter_not (· ∈ S))
  have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hc
  rw [Set.hasDensity_nat_iff]
  apply (show Tendsto _ _ (𝓝 (1 : ℝ)) by simpa using h).congr'
  filter_upwards [eventually_ge_atTop 1] with N hN
  have hsum : ((S ∩ Set.Iio N).ncard : ℝ) + c N = N := by exact_mod_cast hpart N
  change 1 - (c N : ℝ) / N = _
  field_simp
  linarith

-- A symbol in a uniformly recurrent sequence must recur with bounded gaps.
private theorem eq_zero_of_zero_runs {α : Type*} [Zero α] (s : ℕ → α)
    (hrec : IsUniformlyRecurrentSeq s) (hruns : ∀ L : ℕ, ∃ i, ∀ t < L, s (i + t) = 0)
    (n : ℕ) : s n = 0 := by
  obtain ⟨C, hC⟩ := hrec n 1
  have cover (k : ℕ) : ∃ j, n + k ≤ j ∧ j ≤ n + k + C ∧ s j = s n := by
    induction k with
    | zero => exact ⟨n, by omega, by omega, rfl⟩
    | succ k ih =>
      obtain ⟨j, hj, hj', heq⟩ := ih
      by_cases h : n + (k + 1) ≤ j
      · exact ⟨j, h, by omega, heq⟩
      · obtain ⟨u, hu, hu', hnext⟩ := hC j (by
          intro t ht
          have : t = 0 := by omega
          simpa [this] using heq)
        exact ⟨j + u, by omega, by omega, by simpa using hnext 0 (by decide)⟩
  obtain ⟨i, hi⟩ := hruns (n + C + 1)
  obtain ⟨j, hj, hj', heq⟩ := cover i
  have hzero := hi (j - i) (by omega)
  rwa [show i + (j - i) = j by omega, heq] at hzero

end constantTerm_zero_density_mod_prime

open constantTerm_zero_density_mod_prime in
/-- **Density-one zeros of constant terms modulo $p$.** Let $p$ be a prime, let $P$ be a Laurent
polynomial in $r$ variables with integer coefficients, write $\operatorname{ct}[F]$ for the
constant term of a Laurent polynomial $F$, and suppose that $p$ divides $\operatorname{ct}[P^n]$
for some natural number $n$. Then for every Laurent polynomial $Q$ in $r$ variables with integer
coefficients, the set of natural numbers $n$ with $p \mid \operatorname{ct}[P^n Q]$ has natural
density $1$; for every natural number $L$ there is a natural number $i$ such that
$p \mid \operatorname{ct}[P^{i+t} Q]$ for all $t < L$; and either
$p \mid \operatorname{ct}[P^n Q]$ for every $n$, or the sequence of residues
$\operatorname{ct}[P^n Q] \bmod p$ in $\mathbb{Z}/p\mathbb{Z}$ is not uniformly recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Theorem 14 (`jis-2026-26.4.2-thm-14`). -/
public theorem constantTerm_zero_density_mod_prime {r p : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hP : ∃ n, (p : ℤ) ∣ (P ^ n).coeff 0)
    (Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    ({n : ℕ | (p : ℤ) ∣ (P ^ n * Q).coeff 0} : Set ℕ).HasDensity 1 ∧
      (∀ L : ℕ, ∃ i, ∀ t < L, (p : ℤ) ∣ (P ^ (i + t) * Q).coeff 0) ∧
      ((∀ n, (p : ℤ) ∣ (P ^ n * Q).coeff 0) ∨
        ¬ IsUniformlyRecurrentSeq fun n => ((P ^ n * Q).coeff 0 : ZMod p)) := by
  obtain ⟨w, hw⟩ := hP
  obtain ⟨B, d, hB, hd, hz⟩ := exists_zero_digit hp P Q
    (constantTerm_pow_mul_modEq_laurentCartier hp P) hw
  have hruns (L : ℕ) : ∃ i, ∀ t < L, (p : ℤ) ∣ (P ^ (i + t) * Q).coeff 0 := by
    refine ⟨d * B ^ L, fun t ht => ?_⟩
    simpa using hz L 0 t (ht.trans (Nat.lt_pow_self hB))
  refine ⟨density_of_zero_digit hB hd _ hz, hruns, or_iff_not_imp_right.mpr ?_⟩
  simp only [not_not]
  intro hrec n
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
  apply eq_zero_of_zero_runs _ hrec _ n
  intro L
  obtain ⟨i, hi⟩ := hruns L
  exact ⟨i, fun t ht => (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr (hi t ht)⟩

open constantTerm_zero_density_mod_prime in
/-- **Density-one zeros of constant terms modulo $p^a$.** Let $p$ be a prime, let $a$ be a natural
number, and let $\tilde P$ be a Laurent polynomial in $r$ variables with integer coefficients such
that $\tilde P^p \equiv \tilde P(x^p) \pmod{p^a}$ coefficientwise, where $\tilde P(x^p)$ is
obtained from $\tilde P$ by replacing each monomial $x^e$ with $x^{pe}$. Write
$\operatorname{ct}[F]$ for the constant term of a Laurent polynomial $F$, and suppose that $p$
divides $\operatorname{ct}[\tilde P^{n_0}]$ for some natural number $n_0$. Then for every
Laurent polynomial $Q$ in $r$ variables with integer coefficients, the set of natural numbers $n$
such that $p^a$ divides $\operatorname{ct}[\tilde P^n Q]$ has natural density $1$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Lemma 31 (`jis-2026-26.4.2-lem-31`). -/
public theorem constantTerm_tilde_zero_density {r p a : ℕ} (hp : p.Prime)
    (Pt : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hPt : ∀ j, (Pt ^ p).coeff j ≡
      (AddMonoidAlgebra.mapDomain (fun j => p • j) Pt).coeff j [ZMOD (p : ℤ) ^ a])
    (h : ∃ n₀, (p : ℤ) ∣ (Pt ^ n₀).coeff 0) (Q : AddMonoidAlgebra ℤ (Fin r → ℤ)) :
    ({n : ℕ | (p : ℤ) ^ a ∣ (Pt ^ n * Q).coeff 0} : Set ℕ).HasDensity 1 := by
  have hstep : CartierStep p ((p : ℤ) ^ a) Pt :=
    constantTerm_tilde_pow_mul_modEq_laurentCartier hp Pt hPt
  obtain ⟨w, hw⟩ := h
  obtain ⟨n, hn⟩ := exists_dvd_prime_pow hp Pt hstep hw
  obtain ⟨B, d, hB, hd, hz⟩ := exists_zero_digit hp Pt Q hstep hn
  exact density_of_zero_digit hB hd _ hz

/-- **Recurrence of constant-term sequences modulo a prime.** Let $p$ be a prime and let $P$ and
$Q$ be Laurent polynomials in $r$ variables with integer coefficients; write $\mathrm{ct}[F]$ for
the constant term of a Laurent polynomial $F$. If $p \nmid \mathrm{ct}[P^{n_0}]$ for some
$n_0 > 0$, then the sequence of residues $(\mathrm{ct}[P^n Q] \bmod p)_{n \ge 0}$ in
$\mathbb{Z}/p\mathbb{Z}$ is recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Proposition 19 (`jis-2026-26.4.2-prop-19`). -/
public theorem isRecurrentSeq_constantTerm_mod_prime {r p : ℕ} (hp : p.Prime)
    (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hP : ∃ n₀, 0 < n₀ ∧ ¬ (p : ℤ) ∣ (P ^ n₀).coeff 0) :
    IsRecurrentSeq fun n => ((P ^ n * Q).coeff 0 : ZMod p) := by
  obtain ⟨n₀, hn₀, hct⟩ := hP
  -- The return of the coefficient vector supplies a positive exponent with constant term one.
  obtain ⟨d, hd⟩ := exists_sigma_pow_V_contains_V_zero hp P (laurentDeg P) (Nat.le_succ _)
  obtain ⟨j, -, hj⟩ := hd n₀ hct
  let N := p ^ d * n₀ + j
  have hN : 0 < N := (Nat.mul_pos (pow_pos hp.pos d) hn₀).trans_le (Nat.le_add_right _ _)
  have hc : (P ^ N).coeff 0 ≡ 1 [ZMOD p] := by
    have hmem : (0 : Fin r → ℤ) ∈ Fintype.piFinset
        (fun _ : Fin r => Finset.Icc (-(laurentDeg P : ℤ)) (laurentDeg P : ℤ)) := by
      simp [Fintype.mem_piFinset]
    simpa [N] using hj 0 hmem
  intro i ℓ
  let deg (t : ℕ) := laurentDeg (P ^ (i + t) * Q)
  let s := (Finset.range ℓ).sup deg
  refine ⟨p ^ s * N, Nat.mul_pos (pow_pos hp.pos s) hN, seqFactorOccursAt_iff.mpr ?_⟩
  funext j
  let t : ℕ := j
  have ht : t < ℓ := j.isLt
  change ((P ^ (i + p ^ s * N + t) * Q).coeff 0 : ZMod p) =
    ((P ^ (i + t) * Q).coeff 0 : ZMod p)
  have hdeg : deg t < p ^ s :=
    (Finset.le_sup (f := deg) (Finset.mem_range.mpr ht)).trans_lt (Nat.lt_pow_self hp.one_lt)
  have hsplit := constantTerm_pow_mul_modEq_of_laurentDeg_lt hp P (P ^ (i + t) * Q) s N hdeg
  rw [show i + p ^ s * N + t = p ^ s * N + (i + t) by ac_rfl, pow_add, mul_assoc]
  rw [ZMod.intCast_eq_intCast_iff]
  exact hsplit.trans (by simpa only [one_mul] using hc.mul (Int.ModEq.refl _))

namespace LaurentPowerCongruence

-- In a commutative ring, taking a p-th power gains one p-adic digit of a congruence.
private theorem lift_pow_congr {A : Type*} [CommRing A] {p : ℕ} (hp : p.Prime)
    {F G : A} (h : (p : A) ∣ F - G) (e : ℕ) :
    (p : A) ^ (e + 1) ∣ F ^ p ^ e - G ^ p ^ e := by
  induction e with
  | zero => simpa using h
  | succ e ih =>
    let D := F ^ p ^ e - G ^ p ^ e
    have hd : (p : A) ^ (e + 1) ∣ D := ih
    have hhigh : (p : A) ^ (e + 1 + 1) ∣ D ^ p := by
      obtain ⟨c, hc⟩ := hd
      rw [hc, mul_pow, ← pow_mul]
      exact (pow_dvd_pow _ (by nlinarith [hp.two_le] : e + 1 + 1 ≤ (e + 1) * p)).trans
        (dvd_mul_right ..)
    have hlow : (p : A) ^ (e + 1 + 1) ∣ p * D := by
      rw [pow_succ']
      exact mul_dvd_mul_left _ hd
    have ht := hp.dvd_add_pow_sub_pow_of_dvd D (G ^ p ^ e) hhigh hlow
    simpa only [D, sub_add_cancel, pow_succ p e, pow_mul] using ht

-- Read a single coefficient from the prime Cartier identity using the opposite monomial.
private theorem prime_dilate_coeff {r p : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (i : Fin r → ℤ) :
    (P ^ p).coeff i ≡ (mapDomain (fun j => p • j) P).coeff i [ZMOD p] := by
  classical
  let Q : AddMonoidAlgebra ℤ (Fin r → ℤ) := single (-i) 1
  have h := constantTerm_pow_mul_modEq_laurentCartier hp P Q 1 0
  simp only [mul_one, add_zero, pow_one, pow_zero, one_mul] at h
  have hcart : (mapDomain (fun j => p • j) P * Q).coeff 0 = (P * laurentCartier p Q).coeff 0 := by
    simp [coeff_mul_apply_left, Finsupp.sum_mapDomain_index, add_mul,
      coeff_laurentCartier hp.ne_zero]
  rw [← hcart] at h
  simpa [Q] using h

-- Coefficientwise divisibility lifts to divisibility in the Laurent polynomial ring.
private theorem scalar_dvd_of_coeff_dvd {r p : ℕ} (F : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (h : ∀ j, (p : ℤ) ∣ F.coeff j) : (p : AddMonoidAlgebra ℤ (Fin r → ℤ)) ∣ F := by
  let G : AddMonoidAlgebra ℤ (Fin r → ℤ) := .ofCoeff (F.coeff.mapRange (· / (p : ℤ)) (by simp))
  refine ⟨G, ?_⟩
  ext j
  rw [coeff_natCast_mul]
  change F.coeff j = (p : ℤ) * (F.coeff j / p)
  rw [mul_comm, Int.ediv_mul_cancel (h j)]

/-- For a prime `p` and a Laurent polynomial `P` in `r` variables with integer coefficients,
each coefficient of `(P ^ p ^ e) ^ p` is congruent modulo `p ^ (e + 1)` to the same coefficient
of the dilation of `P ^ p ^ e` by `p`, which multiplies every exponent vector by `p`. -/
public theorem power_dilate_congr {r p : ℕ} (hp : p.Prime) (e : ℕ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (j : Fin r → ℤ) :
    ((P ^ p ^ e) ^ p).coeff j ≡ (mapDomain (fun i => p • i) (P ^ p ^ e)).coeff j
      [ZMOD (p : ℤ) ^ (e + 1)] := by
  let A := AddMonoidAlgebra ℤ (Fin r → ℤ)
  let dilate := mapDomainRingHom ℤ (nsmulAddMonoidHom (α := Fin r → ℤ) p)
  have hdiv : (p : A) ∣ P ^ p - dilate P := by
    apply scalar_dvd_of_coeff_dvd
    intro i
    rw [coeff_sub, Finsupp.sub_apply]
    exact Int.modEq_iff_dvd.mp (prime_dilate_coeff hp P i).symm
  obtain ⟨C, hc⟩ := lift_pow_congr hp hdiv e
  have h := congrArg (fun F : A => F.coeff j) hc
  rw [coeff_sub, Finsupp.sub_apply, ← map_pow, ← pow_mul, Nat.mul_comm p, pow_mul] at h
  rw [show (p : A) ^ (e + 1) = ((p ^ (e + 1) : ℕ) : A) by simp, coeff_natCast_mul] at h
  apply Int.ModEq.symm
  apply Int.modEq_iff_dvd.mpr
  exact ⟨C.coeff j, by simpa [dilate] using h⟩

/-- For a prime `p`, a natural number `e` and a Laurent polynomial `P` in `r` variables with
integer coefficients, the constant term of `P ^ p ^ e` is congruent to the constant term of `P`
modulo `p`. This is `constantTerm_pow_mul_modEq_of_laurentDeg_lt` with `R = 1`, `s = e` and
`n = 1`, whose degree condition `laurentDeg 1 = 0 < p ^ e` always holds. -/
public theorem coeff_zero_pow_prime_pow {r p : ℕ} (hp : p.Prime) (e : ℕ)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) : (P ^ p ^ e).coeff 0 ≡ P.coeff 0 [ZMOD p] := by
  have hdeg : laurentDeg (1 : AddMonoidAlgebra ℤ (Fin r → ℤ)) = 0 := by
    simp [laurentDeg, one_def, coeff_single]
  have h := constantTerm_pow_mul_modEq_of_laurentDeg_lt hp P 1 e 1
    (by rw [hdeg]; exact pow_pos hp.pos e)
  simpa [one_def, coeff_single] using h

end LaurentPowerCongruence

open LaurentPowerCongruence

-- For a multiplier supported in the box, its constant term sees only the returned coefficients.
private theorem coeff_zero_mul_of_return {r m q : ℕ}
    (F R : AddMonoidAlgebra ℤ (Fin r → ℤ)) (hR : laurentDeg R ≤ m)
    (hF : ∀ i ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
      F.coeff (-i) ≡ if i = 0 then 1 else 0 [ZMOD q]) :
    (F * R).coeff 0 ≡ R.coeff 0 [ZMOD q] := by
  classical
  conv_rhs => rw [← one_mul R]
  simp only [coeff_mul_apply_right, Finsupp.sum]
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  apply Finset.sum_congr rfl
  intro j hj
  have hjB : j ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m) := by
    apply Fintype.mem_piFinset.mpr
    intro i
    have hi := (laurentDeg_le_iff R m).1 hR j hj i
    exact Finset.mem_Icc.mpr (by omega)
  have hj' := (ZMod.intCast_eq_intCast_iff _ _ q).mpr (hF j hjB)
  by_cases hzero : j = 0
  · subst j
    simpa using congrArg (· * (R.coeff 0 : ZMod q)) hj'
  · simpa [hzero, one_def, coeff_single, Finsupp.single_apply] using
      congrArg (· * (R.coeff j : ZMod q)) hj'


/-- **Recurrence of constant-term sequences modulo a prime power.** Let $p$ be a prime, let
$a \ge 1$, and let $P$ and $Q$ be Laurent polynomials in $r$ variables with integer coefficients;
write $\mathrm{ct}[F]$ for the constant term of a Laurent polynomial $F$. If
$p \nmid \mathrm{ct}[P^{n_0}]$ for some $n_0 > 0$, then the sequence of residues
$(\mathrm{ct}[P^n Q] \bmod p^a)_{n \ge 0}$ in $\mathbb{Z}/p^a\mathbb{Z}$ is recurrent.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Proposition 35 (`jis-2026-26.4.2-prop-35`). -/
public theorem isRecurrentSeq_constantTerm_mod_primePow {r p a : ℕ} (hp : p.Prime)
    (ha : 0 < a) (P Q : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hP : ∃ n₀, 0 < n₀ ∧ ¬ (p : ℤ) ∣ (P ^ n₀).coeff 0) :
    IsRecurrentSeq fun n => ((P ^ n * Q).coeff 0 : ZMod (p ^ a)) := by
  classical
  obtain ⟨e, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  obtain ⟨n₀, hn₀, hct⟩ := hP
  let T := P ^ p ^ e
  have hT : ¬ (p : ℤ) ∣ (T ^ n₀).coeff 0 := by
    have he : T ^ n₀ = (P ^ n₀) ^ p ^ e := by dsimp [T]; rw [← pow_mul, Nat.mul_comm, pow_mul]
    rw [he]
    exact fun hd => hct ((coeff_zero_pow_prime_pow hp e (P ^ n₀)).dvd_iff.mp hd)
  intro i ℓ
  let R := fun t : ℕ => P ^ (i + t) * Q
  let m := max (laurentDeg T) ((Finset.range ℓ).sup fun t => laurentDeg (R t))
  obtain ⟨s, hs⟩ := exists_sigma_pow_V_contains_V_zero_tilde hp T (power_dilate_congr hp e P)
    m ((le_max_left ..).trans (Nat.le_succ _))
  obtain ⟨j, -, hj⟩ := hs n₀ hT
  let N := p ^ s * n₀ + j
  have hN : 0 < N := (Nat.mul_pos (pow_pos hp.pos s) hn₀).trans_le (Nat.le_add_right _ _)
  refine ⟨p ^ e * N, Nat.mul_pos (pow_pos hp.pos e) hN, ?_⟩
  intro t ht
  have hR : laurentDeg (R t) ≤ m :=
    (Finset.le_sup (f := fun t => laurentDeg (R t)) (Finset.mem_range.mpr ht)).trans
      (le_max_right ..)
  change ((P ^ (i + p ^ e * N + t) * Q).coeff 0 : ZMod (p ^ (e + 1))) =
    ((R t).coeff 0 : ZMod (p ^ (e + 1)))
  rw [show i + p ^ e * N + t = (p ^ e * N) + (i + t) by omega,
    pow_add P (p ^ e * N) (i + t), pow_mul P (p ^ e) N, mul_assoc]
  rw [ZMod.intCast_eq_intCast_iff]
  exact_mod_cast coeff_zero_mul_of_return (T ^ N) (R t) hR hj

end

end MetaMathlibExt
