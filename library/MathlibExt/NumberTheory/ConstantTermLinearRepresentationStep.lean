/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.LaurentCartierCongruence
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Data.ZMod.Units

/-!
# Kohen's linear representation step modulo prime powers

For a prime $p$ and natural numbers $a$, $r$ and $m$, the prime-power step expresses a coefficient
of $\tilde P^{pn+k}$ indexed by $-i$ for $i \in T = [-m,m]^r$ as a sum of products of coefficients
of $\tilde P^k$ and $\tilde P^n$ modulo $p^a$. Here $\tilde P$ is a Laurent polynomial with integer
coefficients satisfying $\tilde P^p \equiv \tilde P(x^p) \pmod{p^a}$ coefficientwise and
$\deg \tilde P \le m+1$, and $n$ and $k$ are natural numbers with $k < p$. The step modulo $p$
needs no separate congruence hypothesis.

For a prime $p$ and an integral Laurent polynomial $P$ in $r$ variables with
$\deg P \le m+1$ for a natural number $m$, the digit matrices also give a uniform block width
at which every state with constant coefficient prime to $p$ has a suffix returning it to the
initial coefficient vector. The same conclusion holds modulo $p^a$ under the coefficientwise
dilation congruence: a zero-digit run projects to the constant coefficient, and Euler's theorem
normalizes this unit after a fixed number of representative blocks.

## References

* Nadav Kohen, *A Linear Representation for Constant Term Sequences mod $p^a$ with Applications
  to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2, Lemma 9 and
  Lemma 11 (p. 8), Proposition 15 (p. 10), Lemmas 28 and 30 (p. 14), and Proposition 32 (p. 15).
  https://cs.uwaterloo.ca/journals/JIS/VOL29/Kohen/kohen9.pdf
* The prime-power proof follows `coeff_pow_modEq_sum_gamma_mul_V` in this module, using
  `constantTerm_tilde_pow_mul_modEq_laurentCartier` (Kohen's Lemma 24, p. 13) and the integral
  form of Proposition 6, `laurentCartier_pow_mul_single_eq_sum`, from
  `MathlibExt.NumberTheory.ConstantTermLinearRepresentation`. The return proof composes
  the corresponding digit step with the zero-digit projection from the representation module.
-/

namespace MetaMathlibExt

open AddMonoidAlgebra

/-- **Kohen's linear representation step modulo $p$.** Let $p$ be a prime, let $P$ be a Laurent
polynomial in $r$ variables with integer coefficients, and write $\deg P$ for the largest absolute
value of an exponent of a single variable in a monomial occurring in $P$ ($0$ if $P = 0$). Let $m$
be a natural number with $\deg P \le m + 1$. Write $T = [-m, m]^r \subseteq \mathbb{Z}^r$ and
$[x^e]F$ for the coefficient of $x^e$ in a Laurent polynomial $F$. Then for every natural number
$k < p$, every natural number $n$ and every $i \in T$,
$$[x^{-i}]P^{pn+k} \equiv \sum_{j \in T} [x^{pj - i}]P^k \cdot [x^{-j}]P^n \pmod{p}.$$

With Kohen's $a^n_i = [x^{-i}]P^n$, $\gamma(k) = (a^k_{i-pj})_{i,j \in T}$ and
$V(n) = (a^n_i)_{i \in T}$, this is the entrywise form of $\gamma(k) V(n) = V(pn + k)$ over
$\mathbb{F}_p$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Lemma 9 (`jis-2026-26.4.2-lem-9`). -/
public theorem coeff_pow_modEq_sum_gamma_mul_V {r p : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (m : ℕ) (hm : laurentDeg P ≤ m + 1) (k : ℕ)
    (hk : k < p) (n : ℕ) (i : Fin r → ℤ)
    (hi : i ∈ Fintype.piFinset fun _ : Fin r => Finset.Icc (-(m : ℤ)) m) :
    (P ^ (p * n + k)).coeff (-i) ≡
      ∑ j ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
        (P ^ k).coeff (p • j - i) * (P ^ n).coeff (-j) [ZMOD p] := by
  have h := constantTerm_pow_mul_modEq_laurentCartier hp P (single i 1) n k
  rw [laurentCartier_pow_mul_single_eq_sum hp P m hm k hk i hi, Finset.mul_sum,
    coeff_sum, Finsupp.finsetSum_apply] at h
  simpa only [coeff_mul_single_apply, zero_add, mul_one, Int.mul_comm] using h

/-- **Kohen's linear representation step modulo $p^a$.** Let $p$ be a prime, let $a$ be a natural
number, and let $\tilde P$ be a Laurent polynomial in $r$ variables with integer coefficients such
that $\tilde P^p \equiv \tilde P(x^p) \pmod{p^a}$ coefficientwise, where $\tilde P(x^p)$ is
obtained from $\tilde P$ by replacing each monomial $x^e$ with $x^{pe}$. Write $\deg \tilde P$ for
the largest absolute value of an exponent of a single variable in a monomial occurring in
$\tilde P$ ($0$ if $\tilde P = 0$). Let $m$ be a natural number with $\deg \tilde P \le m + 1$,
and write $T = [-m, m]^r \subseteq \mathbb{Z}^r$ and $[x^e]F$ for the coefficient of $x^e$ in a
Laurent polynomial $F$. Then for every natural number $k < p$, every natural number $n$ and every
$i \in T$,
$$
[x^{-i}]\tilde P^{pn+k} \equiv
\sum_{j \in T} [x^{pj - i}]\tilde P^k \cdot [x^{-j}]\tilde P^n \pmod{p^a}.
$$

This is the entrywise form of Kohen's step $\tilde\gamma(k) \tilde V(n) = \tilde V(pn + k)$ over
$\mathbb{Z}/p^a\mathbb{Z}$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Lemma 28 (`jis-2026-26.4.2-lem-28`). -/
public theorem coeff_tilde_pow_modEq_sum_gamma_mul_V {r p a : ℕ} (hp : p.Prime)
    (Pt : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hPt : ∀ j, (Pt ^ p).coeff j ≡
      (AddMonoidAlgebra.mapDomain (fun j => p • j) Pt).coeff j [ZMOD (p : ℤ) ^ a])
    (m : ℕ) (hm : laurentDeg Pt ≤ m + 1) (k : ℕ) (hk : k < p) (n : ℕ) (i : Fin r → ℤ)
    (hi : i ∈ Fintype.piFinset fun _ : Fin r => Finset.Icc (-(m : ℤ)) m) :
    (Pt ^ (p * n + k)).coeff (-i) ≡
      ∑ j ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
        (Pt ^ k).coeff (p • j - i) * (Pt ^ n).coeff (-j) [ZMOD (p : ℤ) ^ a] := by
  have h := constantTerm_tilde_pow_mul_modEq_laurentCartier hp Pt hPt (single i 1) n k
  rw [laurentCartier_pow_mul_single_eq_sum hp Pt m hm k hk i hi, Finset.mul_sum,
    coeff_sum, Finsupp.finsetSum_apply] at h
  simpa only [coeff_mul_single_apply, zero_add, mul_one, Int.mul_comm] using h

open scoped Matrix in
-- The word and reset argument is common to the ordinary and lifted digit representations.
private theorem coefficientVectorReturn {r p a : ℕ} (hp : p.Prime) (ha : 0 < a)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (m : ℕ)
    (stepCoeff : ∀ k < p, ∀ (n : ℕ) (i : Fin r → ℤ),
      i ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m) →
        (P ^ (p * n + k)).coeff (-i) ≡
          ∑ j ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
            (P ^ k).coeff (p • j - i) * (P ^ n).coeff (-j) [ZMOD (p : ℤ) ^ a]) :
    ∃ t₀ : ℕ, ∀ n : ℕ, ¬ (p : ℤ) ∣ (P ^ n).coeff 0 → ∃ j < p ^ t₀,
      ∀ i ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
        (P ^ (p ^ t₀ * n + j)).coeff (-i) ≡ if i = 0 then 1 else 0 [ZMOD (p : ℤ) ^ a] := by
  classical
  let : NeZero (p ^ a) := ⟨pow_ne_zero _ hp.ne_zero⟩
  let T := Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m)
  let z : ↥T := ⟨0, by simp [T]⟩
  let V (n : ℕ) (i : ↥T) : ZMod (p ^ a) := (P ^ n).coeff (-i.val)
  let A (k : ℕ) : Matrix (↥T) (↥T) (ZMod (p ^ a)) :=
    Matrix.of fun i j => (P ^ k).coeff (p • j.val - i.val)
  have step (n k : ℕ) (hk : k < p) : A k *ᵥ V n = V (p * n + k) := by
    funext i
    have h := (ZMod.intCast_eq_intCast_iff _ _ (p ^ a)).mpr
      (by simpa only [Nat.cast_pow] using stepCoeff k hk n i i.property)
    change (∑ j : ↥T, ((P ^ k).coeff (p • j.val - i.val) : ZMod (p ^ a)) *
      ((P ^ n).coeff (-j.val) : ZMod (p ^ a))) = V (p * n + k) i
    rw [Finset.sum_coe_sort T (fun j => ((P ^ k).coeff (p • j - i.val) : ZMod (p ^ a)) *
      ((P ^ n).coeff (-j) : ZMod (p ^ a)))]
    simpa only [V, Int.cast_sum, Int.cast_mul] using h.symm
  have initial : V 0 = Pi.single z 1 := by
    funext i
    simp [V, z, Pi.single_apply, Subtype.ext_iff, eq_comm, one_def, coeff_single,
      Finsupp.single_apply, apply_ite]
    split <;> simp_all
  -- A fixed-width suffix acts by a product of digit matrices, including for leading zeros.
  let W : ℕ → ℕ → Matrix (↥T) (↥T) (ZMod (p ^ a)) :=
    Nat.rec (fun _ => 1) (fun _ B j => A (j % p) * B (j / p))
  have word (t j n : ℕ) (hj : j < p ^ t) : W t j *ᵥ V n = V (p ^ t * n + j) := by
    induction t generalizing j with
    | zero =>
      have : j = 0 := by simpa using hj
      subst j
      change (1 : Matrix (↥T) (↥T) (ZMod (p ^ a))) *ᵥ V n = _
      simp
    | succ t ih =>
      have hj' : j / p < p ^ t :=
        (Nat.div_lt_iff_lt_mul hp.pos).mpr (by simpa only [pow_succ] using hj)
      change (A (j % p) * W t (j / p)) *ᵥ V n = _
      rw [← Matrix.mulVec_mulVec, ih _ hj', step _ _ (Nat.mod_lt j hp.pos)]
      congr 1
      calc
        p * (p ^ t * n + j / p) + j % p = (p ^ t * p) * n + (j % p + p * (j / p)) := by ring
        _ = p ^ (t + 1) * n + j := by rw [Nat.mod_add_div, pow_succ]
  have word_zero (t : ℕ) : W t 0 = A 0 ^ t := by
    induction t with
    | zero => rfl
    | succ t ih =>
      change A (0 % p) * W t (0 / p) = A 0 ^ (t + 1)
      rw [Nat.zero_mod, Nat.zero_div, ih, pow_succ']
  have zero_digit : A 0 = Matrix.of (fun i j : ↥T => if i.val = p • j.val then 1 else 0) := by
    ext i j
    simp [A, one_def, coeff_single, Finsupp.single_apply, sub_eq_zero, eq_comm, apply_ite]
    split <;> simp_all
  obtain ⟨s, hs⟩ := exists_gammaZero_pow_eq_single_zmod hp a ha r m
  have reset (n : ℕ) : V (p ^ s * n) = V n z • V 0 := by
    have h := word s 0 n (pow_pos hp.pos _)
    rw [word_zero, zero_digit, hs s le_rfl, Matrix.single_mulVec_eq, one_mul, ← initial,
      Nat.add_zero] at h
    exact h.symm
  -- Bound a representative index for each attained residue uniformly in the input index.
  let rep (c : ZMod (p ^ a)) : ℕ := if h : ∃ j, V j z = c then h.choose else 0
  let L : ℕ := Finset.univ.sup rep
  have rep_lt (c : ZMod (p ^ a)) : rep c < p ^ L :=
    (Finset.le_sup (f := rep) (Finset.mem_univ c)).trans_lt (L.lt_pow_self hp.one_lt)
  let φ := (p ^ a).totient
  have hφ : 0 < φ := Nat.totient_pos.mpr (pow_pos hp.pos _)
  refine ⟨s + (φ - 1) * (L + s), fun n hn => ?_⟩
  let c := V n z
  have cop : IsCoprime (p : ℤ) ((P ^ n).coeff 0) := Int.isCoprime_iff_gcd_eq_one.mpr
    (hp.coprime_iff_not_dvd.mpr (Int.natCast_dvd.not.mp hn)).gcd_eq_one
  have hc : IsUnit c := by
    change IsUnit (((P ^ n).coeff (-0) : ℤ) : ZMod (p ^ a))
    rw [neg_zero, ZMod.isUnit_intCast_iff_isCoprime, Nat.cast_pow]
    exact cop.pow_left
  have euler : c ^ φ = 1 := by
    obtain ⟨u, hu⟩ := hc
    rw [← hu, ← Units.val_pow_eq_pow_val, ZMod.pow_totient, Units.val_one]
  let j := rep c
  have hjc : V j z = c := by
    have h : ∃ j, V j z = c := ⟨n, rfl⟩
    simpa only [j, rep, dite_eq_left h] using h.choose_spec
  have hj := rep_lt c
  -- Appending the representative and another reset multiplies the current scalar by c.
  have scale (x : ℕ) (b : ZMod (p ^ a)) (hx : V x = b • V 0) :
      V (p ^ s * (p ^ L * x + j)) = (b * c) • V 0 := by
    have h := word L j x hj
    rw [hx, Matrix.mulVec_smul] at h
    have hbase : W L j *ᵥ V 0 = V j := by simpa using word L j 0 hj
    rw [hbase] at h
    rw [reset, ← h]
    simp only [Pi.smul_apply, smul_eq_mul, hjc]
  have iterate (q : ℕ) : ∃ e < p ^ (s + q * (L + s)),
      V (p ^ (s + q * (L + s)) * n + e) = c ^ (q + 1) • V 0 := by
    induction q with
    | zero =>
      refine ⟨0, pow_pos hp.pos _, ?_⟩
      simpa using reset n
    | succ q ih =>
      let t := s + q * (L + s)
      have ht : s + (q + 1) * (L + s) = s + (L + t) := by
        rw [Nat.succ_mul]
        dsimp [t]
        omega
      obtain ⟨e, he, hstate⟩ := ih
      refine ⟨p ^ s * (p ^ L * e + j), ?_, ?_⟩
      · rw [ht, pow_add, pow_add]
        apply Nat.mul_lt_mul_of_pos_left _ (pow_pos hp.pos _)
        calc
          p ^ L * e + j < p ^ L * (e + 1) := by rw [Nat.mul_succ]; exact Nat.add_lt_add_left hj _
          _ ≤ p ^ L * p ^ t := Nat.mul_le_mul_left _ he
      · rw [ht, pow_add, pow_add]
        have h := scale (p ^ t * n + e) (c ^ (q + 1)) hstate
        rw [pow_succ]
        convert h using 2
        ring
  obtain ⟨e, he, hstate⟩ := iterate (φ - 1)
  rw [show φ - 1 + 1 = φ by omega, euler, one_smul, initial] at hstate
  refine ⟨e, he, fun i hi => ?_⟩
  rw [← Nat.cast_pow, ← ZMod.intCast_eq_intCast_iff]
  have h := congrFun hstate (⟨i, hi⟩ : ↥T)
  simpa only [V, Pi.single_apply, z, Subtype.ext_iff, Int.cast_ite, Int.cast_zero,
    Int.cast_one] using h

/-- **Return to the initial coefficient vector modulo $p$.** Let $p$ be a prime, let
$m \in \mathbb{N}$, and let $P$ be a Laurent polynomial with integer coefficients in variables
$x_1, \dots, x_r$ with $\deg P \le m + 1$, where $\deg P$ is the largest absolute value of an
exponent of a single variable in a monomial occurring in $P$ (and $0$ if $P = 0$). Let
$T = \{-m, \dots, m\}^r$. Then there is $t_0 \in \mathbb{N}$ such that for every $n \in \mathbb{N}$
for which $p$ does not divide the constant term of $P^n$, there is $j < p^{t_0}$ such that for
every $i \in T$ the coefficient of $x^{-i}$ in $P^{p^{t_0} n + j}$ is congruent modulo $p$ to $1$
if $i = 0$ and to $0$ otherwise.

Equivalently, writing $V(n)$ for the vector of coefficients of $x^{-i}$ in $P^n$, $i \in T$,
reduced modulo $p$, the block $V(p^{t_0} n), \dots, V(p^{t_0} n + p^{t_0} - 1)$ contains $V(0)$.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Proposition 15 (`jis-2026-26.4.2-prop-15`). -/
public theorem exists_sigma_pow_V_contains_V_zero {r p : ℕ} (hp : p.Prime)
    (P : AddMonoidAlgebra ℤ (Fin r → ℤ)) (m : ℕ) (hm : laurentDeg P ≤ m + 1) :
    ∃ t₀ : ℕ, ∀ n : ℕ, ¬ (p : ℤ) ∣ (P ^ n).coeff 0 → ∃ j < p ^ t₀,
      ∀ i ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
        (P ^ (p ^ t₀ * n + j)).coeff (-i) ≡ if i = 0 then 1 else 0 [ZMOD p] := by
  simpa only [pow_one] using coefficientVectorReturn (a := 1) hp zero_lt_one P m
    (fun k hk n i hi => by simpa only [pow_one] using
      coeff_pow_modEq_sum_gamma_mul_V hp P m hm k hk n i hi)

/-- **Return to the initial coefficient vector modulo $p^a$.** Let $p$ be a prime, let
$a, m \in \mathbb{N}$, and let $\tilde P$ be a Laurent polynomial with integer coefficients in
variables $x_1, \dots, x_r$ such that for every $j \in \mathbb{Z}^r$ the coefficients of $x^j$ in
$\tilde P(x_1, \dots, x_r)^p$ and in $\tilde P(x_1^p, \dots, x_r^p)$ are congruent modulo $p^a$.
Suppose $\deg \tilde P \le m + 1$, where $\deg \tilde P$ is the largest absolute value of an
exponent of a single variable in a monomial occurring in $\tilde P$ (and $0$ if $\tilde P = 0$),
and let $T = \{-m, \dots, m\}^r$. Then there is $t_0 \in \mathbb{N}$ such that for every
$n \in \mathbb{N}$ for which $p$ does not divide the constant term of $\tilde P^n$, there is
$j < p^{t_0}$ such that for every $i \in T$ the coefficient of $x^{-i}$ in
$\tilde P^{p^{t_0} n + j}$ is congruent modulo $p^a$ to $1$ if $i = 0$ and to $0$ otherwise.

Equivalently, writing $\tilde V(n)$ for the vector of coefficients of $x^{-i}$ in $\tilde P^n$,
$i \in T$, reduced modulo $p^a$, some $\tilde V(p^{t_0} n + j)$ with $j < p^{t_0}$ equals
$\tilde V(0)$. This is the analogue modulo $p^a$ of Proposition 15.

Source: Nadav Kohen, *A Linear Representation for Constant Term Sequences mod p^a with
Applications to Uniform Recurrence*, Journal of Integer Sequences 29 (2026), Article 26.4.2,
Proposition 32 (`jis-2026-26.4.2-prop-32`). -/
public theorem exists_sigma_pow_V_contains_V_zero_tilde {r p a : ℕ} (hp : p.Prime)
    (Pt : AddMonoidAlgebra ℤ (Fin r → ℤ))
    (hPt : ∀ j, (Pt ^ p).coeff j ≡
      (AddMonoidAlgebra.mapDomain (fun j => p • j) Pt).coeff j [ZMOD (p : ℤ) ^ a])
    (m : ℕ) (hm : laurentDeg Pt ≤ m + 1) :
    ∃ t₀ : ℕ, ∀ n : ℕ, ¬ (p : ℤ) ∣ (Pt ^ n).coeff 0 → ∃ j < p ^ t₀,
      ∀ i ∈ Fintype.piFinset (fun _ : Fin r => Finset.Icc (-(m : ℤ)) m),
        (Pt ^ (p ^ t₀ * n + j)).coeff (-i) ≡ if i = 0 then 1 else 0 [ZMOD (p : ℤ) ^ a] := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · exact ⟨0, fun _ _ => ⟨0, by simp, fun _ _ => by simp [Int.ModEq]⟩⟩
  · exact coefficientVectorReturn hp ha Pt m (coeff_tilde_pow_modEq_sum_gamma_mul_V hp Pt hPt m hm)

end MetaMathlibExt
