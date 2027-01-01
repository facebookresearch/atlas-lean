/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesPrimaryFiveCarmichaelPairsOfPrimeKTuples
public import MathlibExt.NumberTheory.UniversalLinearDForm
import Mathlib.Tactic.NormNum.LegendreSymbol
import MathlibExt.NumberTheory.AbsoluteLucasPseudoprimesIsSignatureCarmichaelIff

/-!
# Primary and secondary thirteen-Carmichael numbers and common forms with five

The construction for $13$ also works for $5$ on the subprogression $x = 5z$:
the Jacobi signs at all four factors agree, so the same divisibilities and digit bounds
apply. Each three-factor product only requires primality of its own factors.

## References

* [Christian Ballot, *On Absolute Lucas Pseudoprimes* (Theorems 9 and 10)][ballot2026absolute].
-/

namespace MetaMathlibExt

@[expose] public section

private def factor (j : Fin 4) (x : ℕ) : ℕ :=
  match j.val with
  | 0 => 78 * x + 137
  | 1 => 78 * x + 139
  | 2 => 468 * x + 827
  | _ => 468 * x + 829

private def indices (i : Fin 3) : List (Fin 4) :=
  match i.val with
  | 0 => [0, 1, 2]
  | 1 => [0, 1, 3]
  | _ => [0, 1, 2, 3]

private def factors (i : Fin 3) (x : ℕ) : List ℕ :=
  (indices i).map (fun j => factor j x)

private def number (i : Fin 3) (x : ℕ) : ℕ :=
  match i.val with
  | 0 => factor 0 x * factor 1 x * factor 2 x
  | 1 => factor 0 x * factor 1 x * factor 3 x
  | _ => factor 0 x * factor 1 x * factor 2 x * factor 3 x

private def sign (j : Fin 4) : ℤ :=
  if j = 0 ∨ j = 2 then -1 else 1

private def signature (i : Fin 3) : List ℤ :=
  (indices i).map sign

private def digitList (i : Fin 3) (j : Fin 4) (x : ℕ) : List ℕ :=
  match i.val, j.val with
  | 0, 0 => [0, 10, 17, 6]
  | 0, 1 => [0, 14, 78 * x + 120, 5]
  | 0, _ => [0, 13 * x + 22, 13 * x + 23]
  | 1, 0 => [0, 14, 19, 6]
  | 1, 1 => [0, 10, 78 * x + 122, 5]
  | 1, _ => [0, 455 * x + 805, 13 * x + 22]
  | _, 0 => if x = 0 then [0, 70, 42, 8, 37] else [0, 70, 179, 144, 36]
  | _, 1 => match x with
    | 0 => [0, 69, 39, 135, 34]
    | t + 1 => [0, 78 * t + 147, 178, 78 * t + 73, 35]
  | _, 2 => [0, 26 * x + 44, 39 * x + 68, 13 * x + 23]
  | _, _ => [0, 26 * x + 48, 429 * x + 759, 13 * x + 22]

private lemma number_eq_prod (i : Fin 3) (x : ℕ) : number i x = (factors i x).prod := by
  fin_cases i <;> simp [number, factors, indices, mul_assoc]

private lemma factor_bounds (j : Fin 4) (x : ℕ) : 13 < factor j x := by
  fin_cases j <;> simp [factor]

private lemma factor_odd (j : Fin 4) (x : ℕ) : Odd (factor j x) := by
  rw [Nat.odd_iff]
  fin_cases j <;> norm_num [factor, Nat.add_mod, Nat.mul_mod]

private lemma factor_jacobi (j : Fin 4) (x : ℕ) : jacobiSym 13 (factor j x) = sign j := by
  change jacobiSym ((13 : ℕ) : ℤ) (factor j x) = sign j
  rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (factor_odd j x),
    jacobiSym.mod_left]
  fin_cases j <;> norm_num [factor, sign, Int.add_emod, Int.mul_emod]

private lemma number_jacobi (i : Fin 3) (x : ℕ) :
    jacobiSym 13 (number i x) = (signature i).prod := by
  rw [number_eq_prod, jacobiSym.list_prod_right]
  · simp [factors, signature, List.map_map, Function.comp_def, factor_jacobi]
  · intro p hp
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hp
    have := factor_bounds j x
    omega

private lemma digits_identity (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    Nat.ofDigits (factor j x) (digitList i j x) = number i x := by
  fin_cases i <;> fin_cases j <;>
    simp only [indices, List.mem_cons, List.not_mem_nil, or_false, Fin.reduceFinMk,
      Fin.isValue, Fin.reduceEq, or_true] at hj
  · change Nat.ofDigits (78 * x + 137) [0, 10, 17, 6] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 139) [0, 14, 78 * x + 120, 5] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 827) [0, 13 * x + 22, 13 * x + 23] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 137) [0, 14, 19, 6] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 139) [0, 10, 78 * x + 122, 5] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 829) [0, 455 * x + 805, 13 * x + 22] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (78 * x + 137)
      (if x = 0 then [0, 70, 42, 8, 37] else [0, 70, 179, 144, 36]) =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    cases x with
    | zero => norm_num [Nat.ofDigits]
    | succ t =>
      simp only [Nat.succ_ne_zero, ↓reduceIte]
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
  · change Nat.ofDigits (78 * x + 139)
      (match x with
      | 0 => [0, 69, 39, 135, 34]
      | t + 1 => [0, 78 * t + 147, 178, 78 * t + 73, 35]) =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    cases x with
    | zero => norm_num [Nat.ofDigits]
    | succ t =>
      simp only [Nat.ofDigits, Nat.cast_id]
      ring
  · change Nat.ofDigits (468 * x + 827) [0, 26 * x + 44, 39 * x + 68, 13 * x + 23] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring
  · change Nat.ofDigits (468 * x + 829) [0, 26 * x + 48, 429 * x + 759, 13 * x + 22] =
      (78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829)
    simp only [Nat.ofDigits, Nat.cast_id]
    ring

private lemma digits_bounds (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    (∀ d ∈ digitList i j x, d < factor j x) ∧
      (∀ h : digitList i j x ≠ [], (digitList i j x).getLast h ≠ 0) := by
  fin_cases i <;> fin_cases j <;> simp [indices] at hj
  all_goals cases x <;> simp [digitList, factor, List.getLast_cons]
  all_goals omega

private lemma number_digits (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    Nat.digits (factor j x) (number i x) = digitList i j x := by
  rw [← digits_identity i j x hj]
  exact Nat.digits_ofDigits _ (by have := factor_bounds j x; omega) _
    (digits_bounds i j x hj).1 (digits_bounds i j x hj).2

private lemma primary_bound (i : Fin 3) (hi : i < 2) (j : Fin 4) (x : ℕ)
    (hj : j ∈ indices i) :
    |lucasDigitSum 13 (factor j x) (number i x) - jacobiSym 13 (number i x)| ≤
      (factor j x : ℤ) - jacobiSym 13 (factor j x) := by
  rw [lucasDigitSum, number_digits i j x hj, factor_jacobi, number_jacobi]
  fin_cases i <;> fin_cases j <;> simp [indices] at hj <;> simp at hi
  all_goals norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
    List.mapIdx_nil]
  all_goals first | omega | (rw [abs_lt]; omega)

private lemma secondary_bound (j : Fin 4) (x : ℕ) :
    |lucasDigitSum 13 (factor j x) (number 2 x) - jacobiSym 13 (number 2 x)| ≤
      2 * ((factor j x : ℤ) - jacobiSym 13 (factor j x)) := by
  rw [lucasDigitSum, number_digits 2 j x (by fin_cases j <;> simp [indices]),
    factor_jacobi, number_jacobi]
  fin_cases j <;> cases x <;>
    norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
      List.mapIdx_nil]
  all_goals first | omega | (rw [abs_le]; omega)

private lemma secondary_witness (x : ℕ) :
    (factor 1 x : ℤ) - jacobiSym 13 (factor 1 x) <
      |lucasDigitSum 13 (factor 1 x) (number 2 x) - jacobiSym 13 (number 2 x)| := by
  rw [lucasDigitSum, number_digits 2 1 x (by simp [indices]), factor_jacobi, number_jacobi]
  cases x <;> norm_num [digitList, signature, indices, sign, factor, List.mapIdx_cons,
    List.mapIdx_nil]
  rw [abs_of_nonneg (by omega)]
  omega

private def localQuotient (i : Fin 3) (j : Fin 4) (x : ℕ) : ℤ :=
  match i.val, j.val with
  | 0, 0 => 36504 * (x : ℤ) ^ 2 + 129090 * (x : ℤ) + 114120
  | 0, 1 => 36504 * (x : ℤ) ^ 2 + 129090 * (x : ℤ) + 114120
  | 0, 2 => 6084 * (x : ℤ) ^ 2 + 21515 * (x : ℤ) + 19020
  | 1, 0 => 36504 * (x : ℤ) ^ 2 + 129246 * (x : ℤ) + 114396
  | 1, 1 => 36504 * (x : ℤ) ^ 2 + 129246 * (x : ℤ) + 114396
  | 1, 3 => 6084 * (x : ℤ) ^ 2 + 21541 * (x : ℤ) + 19066
  | 2, 0 => 17083872 * (x : ℤ) ^ 3 + 90675936 * (x : ℤ) ^ 2 + 160423770 * (x : ℤ) + 94605486
  | 2, 1 => 17083872 * (x : ℤ) ^ 3 + 90675936 * (x : ℤ) ^ 2 + 160423770 * (x : ℤ) + 94605486
  | 2, 2 => 2847312 * (x : ℤ) ^ 3 + 15112656 * (x : ℤ) ^ 2 + 26737295 * (x : ℤ) + 15767581
  | 2, 3 => 2847312 * (x : ℤ) ^ 3 + 15112656 * (x : ℤ) ^ 2 + 26737295 * (x : ℤ) + 15767581
  | _, _ => 0

private lemma local_dvd (i : Fin 3) (j : Fin 4) (x : ℕ) (hj : j ∈ indices i) :
    (factor j x : ℤ) - sign j ∣ (number i x : ℤ) - (signature i).prod := by
  refine ⟨localQuotient i j x, ?_⟩
  fin_cases i <;> fin_cases j <;> simp [indices] at hj
  all_goals simp only [number, indices, signature, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil]
  all_goals dsimp [factor, sign, localQuotient]
  all_goals (push_cast; ring)

private lemma factors_strict (i : Fin 3) (x : ℕ) :
    (factors i x).Pairwise (· < ·) := by
  fin_cases i <;> simp [factors, indices, List.pairwise_cons, factor] <;> omega

private lemma number_pos (i : Fin 3) (x : ℕ) : 0 < number i x := by
  fin_cases i <;> simp [number, factor]

private lemma number_odd (i : Fin 3) (x : ℕ) : Odd (number i x) := by
  fin_cases i
  · exact ((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 2 x)
  · exact ((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 3 x)
  · exact (((factor_odd 0 x).mul (factor_odd 1 x)).mul (factor_odd 2 x)).mul
      (factor_odd 3 x)

-- Each triple only needs primality of the three factors it uses.
private lemma primeFactorsList_of_selected_primes (i : Fin 3) (x : ℕ)
    (hp : ∀ p ∈ factors i x, p.Prime) :
    (number i x).primeFactorsList = factors i x := by
  have hperm := Nat.primeFactorsList_unique (number_eq_prod i x).symm hp
  exact (List.Perm.eq_of_pairwise' ((factors_strict i x).imp (fun h => h.le))
    (Nat.primeFactorsList_sorted _).pairwise hperm).symm

private lemma primeFactorsList_eq (i : Fin 3) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) :
    (number i x).primeFactorsList = factors i x := by
  apply primeFactorsList_of_selected_primes
  intro p hmem
  obtain ⟨j, _, rfl⟩ := List.mem_map.mp hmem
  exact hp j

private lemma family_signature (i : Fin 3) (x : ℕ)
    (hfac : (number i x).primeFactorsList = factors i x) :
    IsSignatureCarmichael (signature i) (number i x) := by
  have hsign : ∀ e ∈ signature i, e = 1 ∨ e = -1 := by
    fin_cases i <;> norm_num [signature, indices, sign]
  have hlen : 2 ≤ (signature i).length := by fin_cases i <;> decide
  have hsf : Squarefree (number i x) :=
    (Nat.squarefree_iff_nodup_primeFactorsList (number_pos i x).ne').mpr
      (hfac ▸ (factors_strict i x).nodup)
  apply (isSignatureCarmichael_iff hsign hlen (number_odd i x)).mpr
  refine ⟨hsf, ?_, ?_⟩
  · rw [hfac]
    simp [factors, signature]
  · intro pe hpe
    rw [hfac, factors, signature] at hpe
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hpe
    rw [List.getElem_zip, List.getElem_map, List.getElem_map]
    exact local_dvd i _ x (List.getElem_mem _)

private lemma family_carmichael (i : Fin 3) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) : IsDCarmichael 13 (number i x) := by
  have hfac := primeFactorsList_eq i x hp
  apply (family_signature i x hfac).2.2.2.2.2 13 (by norm_num)
  rw [hfac]
  simp [factors, signature, List.map_map, Function.comp_def, factor_jacobi]

-- The digit bounds depend on the discriminant only through the Jacobi symbols.
private lemma family_degree {D : ℤ} (i : Fin 3) (x : ℕ)
    (hfac : (number i x).primeFactorsList = factors i x)
    (hc : IsDCarmichael D (number i x)) (hj : ∀ j, jacobiSym D (factor j x) = sign j) :
    if i < 2 then IsPrimaryDCarmichael D (number i x)
    else IsSecondaryDCarmichael D (number i x) := by
  have hn : jacobiSym D (number i x) = (signature i).prod := by
    rw [← Nat.prod_primeFactorsList (number_pos i x).ne', jacobiSym.list_prod_right
      (fun p h => (Nat.prime_of_mem_primeFactorsList h).ne_zero), hfac]
    simp [factors, signature, Function.comp_def, hj]
  split
  · rename_i hi
    refine ⟨hc, fun p h => ?_⟩
    rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac] at h
    obtain ⟨j, hj', rfl⟩ := List.mem_map.mp h
    simpa only [lucasDigitSum, hn, hj, number_jacobi, factor_jacobi] using
      primary_bound i hi j x hj'
  · rename_i hi
    have hi' : i = 2 := by omega
    subst i
    refine ⟨hc, ?_, factor 1 x, ?_, ?_⟩
    · intro p h
      rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac] at h
      obtain ⟨j, _, rfl⟩ := List.mem_map.mp h
      simpa only [lucasDigitSum, hn, hj, number_jacobi, factor_jacobi] using secondary_bound j x
    · rw [Nat.mem_primeFactors_iff_mem_primeFactorsList, hfac]
      simp [factors, indices]
    · simpa only [lucasDigitSum, hn, hj, number_jacobi, factor_jacobi] using secondary_witness x

private lemma family_primary (i : Fin 3) (hi : i < 2) (x : ℕ)
    (hp : ∀ j : Fin 4, (factor j x).Prime) :
    IsPrimaryDCarmichael 13 (number i x) ∧
      (number i x).primeFactorsList.map (fun p => jacobiSym 13 p) = signature i := by
  have hfac := primeFactorsList_eq i x hp
  have h := family_degree i x hfac (family_carmichael i x hp) (fun j => factor_jacobi j x)
  rw [ite_eq_left hi] at h
  refine ⟨h, ?_⟩
  rw [hfac]
  simp [factors, signature, Function.comp_def, factor_jacobi]

private lemma family_secondary (x : ℕ) (hp : ∀ j : Fin 4, (factor j x).Prime) :
    IsSecondaryDCarmichael 13 (number 2 x) :=
  family_degree 2 x (primeFactorsList_eq 2 x hp) (family_carmichael 2 x hp)
    (fun j => factor_jacobi j x)

/-- **Primary and secondary $13$-Carmichael numbers from prime quadruples.** Assume the prime
$k$-tuples conjecture (the paper's Conjecture 1) in the following form: for every finite list
of linear forms $a_i x + b_i$ with integers $a_i \ge 1$ and $b_i$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely
many natural numbers $x$ at which every $a_i x + b_i$ is a positive prime.
For a natural number $x$ put $p = 78x + 137$, $q = 78x + 139$, $r = 468x + 827$ and
$s = 468x + 829$. Then, first, for every natural number $x$ with $p$, $q$, $r$ and $s$ all
prime: $pqr$ and $pqs$ are primary $13$-Carmichael numbers; the Jacobi symbols
$(13 \mid \cdot)$ at the prime factors of $pqr$, listed in increasing order, are $-1, 1, -1$,
and those at the prime factors of $pqs$ are $-1, 1, 1$; and $pqrs$ is a secondary
$13$-Carmichael number. Second, there are infinitely many natural numbers $x$ with $p$, $q$,
$r$ and $s$ all prime.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 9 (`integers-2026-A102-thm-9`). -/
public theorem primaryThirteenCarmichael_pairs_of_primeKTuples
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    (∀ x : ℕ, (78 * x + 137).Prime → (78 * x + 139).Prime → (468 * x + 827).Prime →
      (468 * x + 829).Prime →
      IsPrimaryDCarmichael 13 ((78 * x + 137) * (78 * x + 139) * (468 * x + 827)) ∧
      IsPrimaryDCarmichael 13 ((78 * x + 137) * (78 * x + 139) * (468 * x + 829)) ∧
      (((78 * x + 137) * (78 * x + 139) * (468 * x + 827)).primeFactorsList.map
        fun p => jacobiSym 13 p) = [-1, 1, -1] ∧
      (((78 * x + 137) * (78 * x + 139) * (468 * x + 829)).primeFactorsList.map
        fun p => jacobiSym 13 p) = [-1, 1, 1] ∧
      IsSecondaryDCarmichael 13
        ((78 * x + 137) * (78 * x + 139) * (468 * x + 827) * (468 * x + 829))) ∧
    {x : ℕ | (78 * x + 137).Prime ∧ (78 * x + 139).Prime ∧ (468 * x + 827).Prime ∧
      (468 * x + 829).Prime}.Infinite
    := by
  constructor
  · intro x hp hq hr hs
    have hprime : ∀ j : Fin 4, (factor j x).Prime := by
      intro j
      fin_cases j
      · exact hp
      · exact hq
      · exact hr
      · exact hs
    have h₀ := family_primary 0 (by decide) x hprime
    have h₁ := family_primary 1 (by decide) x hprime
    simpa [number, indices, signature, sign, factor, mul_assoc] using
      And.intro h₀.1 (And.intro h₁.1
        (And.intro h₀.2 (And.intro h₁.2 (family_secondary x hprime))))
  · let l : List (ℤ × ℤ) := [(78, 137), (78, 139), (468, 827), (468, 829)]
    have hpos : ∀ ab ∈ l, 1 ≤ ab.1 := by norm_num [l]
    have hadm : ∀ ℓ : ℕ, ℓ.Prime →
        ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod := by
      intro ℓ hℓ
      by_contra! h
      have hd (x : ℕ) : ℓ ∣ number 2 x := by
        have hx := h (x : ℤ)
        have heval : (l.map fun ab => ab.1 * (x : ℤ) + ab.2).prod =
            (number 2 x : ℤ) := by
          simp [l, number, factor, Nat.cast_mul, Nat.cast_add, mul_assoc]
        rw [heval] at hx
        exact_mod_cast hx
      have hg := Nat.dvd_gcd (hd 0) (hd 1)
      have he : Nat.gcd (number 2 0) (number 2 1) = 1 := by
        norm_num [number, factor]
      rw [he] at hg
      exact hℓ.ne_one (Nat.dvd_one.mp hg)
    apply (hk l hpos hadm).mono
    intro x hx
    have h₀ := (hx (78, 137) (by simp [l])).2
    have h₁ := (hx (78, 139) (by simp [l])).2
    have h₂ := (hx (468, 827) (by simp [l])).2
    have h₃ := (hx (468, 829) (by simp [l])).2
    exact ⟨by exact_mod_cast h₀, by exact_mod_cast h₁,
      by exact_mod_cast h₂, by exact_mod_cast h₃⟩

/-! ## The common progression for $5$ and $13$ -/

private lemma common_factor_jacobi {D : ℤ} (hD : D ∈ ({5, 13} : Finset ℤ))
    (z : ℕ) (j : Fin 4) : jacobiSym D (factor j (5 * z)) = sign j := by
  rcases Finset.mem_insert.mp hD with rfl | h
  · change jacobiSym ((5 : ℕ) : ℤ) _ = _
    rw [jacobiSym.quadratic_reciprocity_one_mod_four (by decide) (factor_odd j _),
      jacobiSym.mod_left]
    fin_cases j <;> norm_num [factor, sign, Int.add_emod, Int.mul_emod]
  · rw [Finset.mem_singleton.mp h, factor_jacobi]

private lemma common_product_of_primes {D : ℤ} (hD : D ∈ ({5, 13} : Finset ℤ))
    (z : ℕ) (i : Fin 3) (hp : ∀ p ∈ factors i (5 * z), p.Prime) :
    (number i (5 * z)).primeFactorsList.map (fun p => jacobiSym D p) = signature i ∧
      (if i < 2 then IsPrimaryDCarmichael D (number i (5 * z))
       else IsSecondaryDCarmichael D (number i (5 * z))) := by
  have hfac := primeFactorsList_of_selected_primes i (5 * z) hp
  have hj := common_factor_jacobi hD z
  have hsig : (number i (5 * z)).primeFactorsList.map (fun p => jacobiSym D p) =
      signature i := by
    rw [hfac]
    simp [factors, signature, Function.comp_def, hj]
  have hc := (family_signature i (5 * z) hfac).2.2.2.2.2 D (by simp at hD; omega) hsig
  exact ⟨hsig, family_degree i (5 * z) hfac hc hj⟩

private def commonForm (j : Fin 4) : ℤ × ℤ :=
  ![(390, 137), (390, 139), (2340, 827), (2340, 829)] j

private lemma common_forms_admissible (i : Fin 3) (ℓ : ℕ) (hℓ : ℓ.Prime) :
    ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ ((List.map commonForm (indices i)).map
      fun ab => ab.1 * x + ab.2).prod := by
  -- The values at zero and one are coprime for each of the three products.
  by_contra! h
  apply (Nat.prime_iff_prime_int.mp hℓ).not_isUnit
  refine IsCoprime.isUnit_of_dvd' ?_ (h 0) (h 1)
  rw [Int.isCoprime_iff_gcd_eq_one]
  fin_cases i <;> decide

private lemma common_universal {D : ℤ} (hD : D ∈ ({5, 13} : Finset ℤ)) (i : Fin 3) :
    IsUniversalLinearDForm D (signature i) ((indices i).map commonForm) := by
  refine ⟨by fin_cases i <;> decide, common_forms_admissible i, ?_⟩
  intro x hx
  have hx₀ : 0 < 390 * x + 137 := (hx (390, 137) (by fin_cases i <;> decide)).1
  obtain ⟨z, rfl⟩ : ∃ z : ℕ, x = z := ⟨x.toNat, by omega⟩
  have heval : (((indices i).map commonForm).map
      fun ab => (ab.1 * (z : ℤ) + ab.2).natAbs) = factors i (5 * z) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro j _
    fin_cases j <;> norm_num [Function.comp_def, commonForm, factor, ← mul_assoc]
    all_goals
      rw [Int.natAbs_add_of_nonneg (by positivity) (by decide), Int.natAbs_mul,
        Int.natAbs_natCast]
      rfl
  have hp : ∀ p ∈ factors i (5 * z), p.Prime := by
    rw [← heval]
    intro p hp
    obtain ⟨ab, hab, rfl⟩ := List.mem_map.mp hp
    exact (hx ab hab).2
  rw [heval, ← number_eq_prod]
  obtain ⟨hs, hc⟩ := common_product_of_primes hD z i hp
  exact ⟨by split at hc <;> exact hc.1, hs⟩

/-- **Universal $5$- and $13$-forms from prime quadruples.** Assume the prime
$k$-tuples conjecture (the paper's Conjecture 1) in the following form: for every finite list
of linear forms $a_i x + b_i$ with integers $a_i \ge 1$ and $b_i$ such that for every prime
$\ell$ there is an integer $x$ with $\ell \nmid \prod_i (a_i x + b_i)$, there are infinitely
many natural numbers $x$ at which every $a_i x + b_i$ is a positive prime.
Then, first, for $D = 5$ and for $D = 13$: the products of linear factors
$(390z + 137)(390z + 139)(2340z + 827)$ and $(390z + 137)(390z + 139)(2340z + 829)$ are
universal $D$-forms with respect to the signatures $(-1, 1, -1)$ and $(-1, 1, 1)$
respectively; the product $(390z + 137)(390z + 139)(2340z + 827)(2340z + 829)$ is a
universal $D$-form with respect to the signature $(-1, 1, -1, 1)$; and for every natural
number $z$ with $390z + 137$ and $390z + 139$ prime, the first product is a primary
$D$-Carmichael number if $2340z + 827$ is prime, the second is a primary $D$-Carmichael
number if $2340z + 829$ is prime, and the four-factor product is a secondary $D$-Carmichael
number if both are prime. Second, there are infinitely many natural numbers $z$ at which all
four factors are prime.

The paper (and the record) print "universal 7- and 13-forms"; $7 \not\equiv 0, 1 \pmod 4$ is
not a discriminant, and the next sentence and the proof (combining the $5$-form of Theorem 8
with the $13$-form of Theorem 9) fix it as $5$.

Source: Christian Ballot, *On Absolute Lucas Pseudoprimes*, INTEGERS 26 (2026), Article A102,
Theorem 10 (`integers-2026-A102-thm-10`). -/
public theorem universal_fiveThirteen_forms
    (hk : ∀ l : List (ℤ × ℤ), (∀ ab ∈ l, 1 ≤ ab.1) →
      (∀ ℓ : ℕ, ℓ.Prime → ∃ x : ℤ, ¬ (ℓ : ℤ) ∣ (l.map fun ab => ab.1 * x + ab.2).prod) →
      {x : ℕ | ∀ ab ∈ l,
        0 < ab.1 * (x : ℤ) + ab.2 ∧ (ab.1 * (x : ℤ) + ab.2).natAbs.Prime}.Infinite) :
    (∀ D ∈ ({5, 13} : Finset ℤ),
      IsUniversalLinearDForm D [-1, 1, -1] [(390, 137), (390, 139), (2340, 827)] ∧
      IsUniversalLinearDForm D [-1, 1, 1] [(390, 137), (390, 139), (2340, 829)] ∧
      IsUniversalLinearDForm D [-1, 1, -1, 1]
        [(390, 137), (390, 139), (2340, 827), (2340, 829)] ∧
      ∀ z : ℕ, (390 * z + 137).Prime → (390 * z + 139).Prime →
        ((2340 * z + 827).Prime →
          IsPrimaryDCarmichael D ((390 * z + 137) * (390 * z + 139) * (2340 * z + 827))) ∧
        ((2340 * z + 829).Prime →
          IsPrimaryDCarmichael D ((390 * z + 137) * (390 * z + 139) * (2340 * z + 829))) ∧
        ((2340 * z + 827).Prime → (2340 * z + 829).Prime →
          IsSecondaryDCarmichael D
            ((390 * z + 137) * (390 * z + 139) * (2340 * z + 827) * (2340 * z + 829)))) ∧
    {z : ℕ | (390 * z + 137).Prime ∧ (390 * z + 139).Prime ∧ (2340 * z + 827).Prime ∧
      (2340 * z + 829).Prime}.Infinite := by
  constructor
  · intro D hD
    refine ⟨common_universal hD 0, common_universal hD 1, common_universal hD 2, ?_⟩
    intro z hp hq
    have prod (i : Fin 3) (h : ∀ p ∈ factors i (5 * z), p.Prime) :=
      (common_product_of_primes hD z i h).2
    refine ⟨fun hr => ?_, fun hs => ?_, fun hr hs => ?_⟩
    · simpa [number, factor, ← mul_assoc] using prod 0 (by
        simp [factors, indices, factor, ← mul_assoc, hp, hq, hr])
    · simpa [number, factor, ← mul_assoc] using prod 1 (by
        simp [factors, indices, factor, ← mul_assoc, hp, hq, hs])
    · simpa [number, factor, ← mul_assoc] using prod 2 (by
        simp [factors, indices, factor, ← mul_assoc, hp, hq, hr, hs])
  · apply (hk ((indices 2).map commonForm) (by decide) (common_forms_admissible 2)).mono
    intro z hz
    exact ⟨by exact_mod_cast (hz (390, 137) (by decide)).2,
      by exact_mod_cast (hz (390, 139) (by decide)).2,
      by exact_mod_cast (hz (2340, 827) (by decide)).2,
      by exact_mod_cast (hz (2340, 829) (by decide)).2⟩

end

end MetaMathlibExt
