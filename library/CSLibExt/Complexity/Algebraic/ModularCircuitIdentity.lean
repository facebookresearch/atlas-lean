/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.Algebraic.StraightLineProgram
public import Mathlib.Algebra.MvPolynomial.SchwartzZippel
public import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic

/-!
# A finite modular test for integer straight-line circuits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4, pp. 14–15;
§2.2.2, Theorem 2.12, p. 19; §2.5, Problem 2.4, p. 41: Vadhan states integer circuit identity
testing is in co-RP and asks for a modular proof. Here a gatewise test and finite detection
bounds are proved, not polynomial time or class membership. -/

namespace Cslib.Complexity.Algebraic.ModularCircuitIdentity

open Cslib.Complexity.Algebraic MvPolynomial Finset

private abbrev Prog (n r : ℕ) := StraightLineProgram ℤ (Fin n) Unit r
private abbrev Op (n r : ℕ) := ArithmeticOperand ℤ (Fin n) r
private abbrev Gate (n r : ℕ) := ArithmeticGate ℤ (Fin n) r

variable {n r : ℕ}

private def readOp {R : Type*} [CommRing R] (x : Fin n → R) (v : Fin r → R) : Op n r → R
  | .constant c => c
  | .input i => x i
  | .node j => v j

private def perform {R : Type*} [CommRing R] (x : Fin n → R) (v : Fin r → R) : Gate n r → R
  | .add a b => readOp x v a + readOp x v b
  | .sub a b => readOp x v a - readOp x v b
  | .mul a b => readOp x v a * readOp x v b

private def interpret {R : Type*} [CommRing R] (x : Fin n → R) :
    {r : ℕ} → Prog n r → (Fin r → R) → R
  | _, .ret o, v => readOp x v (o ())
  | _, .step g rest, v => interpret x rest (Fin.snoc v (perform x v g))

/-- **Value of a shared straight-line circuit in a ring.** Interpret a one-output program on
$n$ inputs, starting with no stored gate values, in any commutative ring $R$. Integer literals
are cast into $R$; each addition, subtraction or multiplication appends its value for later
references. An earlier result may be read more than once, including twice in a single gate.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, pp. 13–15,
and §2.2.2, Theorem 2.12, p. 19: the book treats integer polynomials represented by circuits,
where sharing allows exponential degree. Here one-output straight-line evaluation with shared
registers and integer literals is defined over commutative rings. -/
public def value {R : Type*} [CommRing R] (c : StraightLineProgram ℤ (Fin n) Unit 0)
    (x : Fin n → R) : R := interpret x c Fin.elim0

private lemma naturality {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (x : Fin n → R) (p : Prog n r) (v : Fin r → R) :
    φ (interpret x p v) = interpret (fun i ↦ φ (x i)) p (fun j ↦ φ (v j)) := by
  have hop {k} (w : Fin k → R) (a : Op n k) : φ (readOp x w a) =
      readOp (fun i ↦ φ (x i)) (fun j ↦ φ (w j)) a := by cases a <;> simp [readOp]
  induction p with
  | ret o => exact hop v (o ())
  | step g rest ih =>
    rw [interpret, interpret, ih]
    congr 1
    funext j
    refine Fin.lastCases ?_ (fun i ↦ ?_) j
    · simp only [Fin.snoc_last]; cases g <;> simp [perform, hop]
    · simp only [Fin.snoc_castSucc]

private lemma map_value {R T : Type*} [CommRing R] [CommRing T] (φ : R →+* T)
    (c : Prog n 0) (x : Fin n → R) : φ (value c x) = value c (fun i ↦ φ (x i)) := by
  rw [value, value, naturality]
  congr 1; funext j; exact j.elim0

/-- **One modular zero test.** A straight-line circuit over the integers accepts an integer
input tuple $x$ at modulus $m$ exactly when its bottom-up evaluation in $\mathbb Z/m$ is zero.
For random testing the modulus is positive; composite moduli are allowed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.4(1)–(2), p. 41:
the exercise asks about detecting a nonzero integer using a random positive modulus and applying
this to circuits. Here one gatewise modular acceptance test is defined; the modulus need not be
prime. -/
@[expose] public def accepts (c : StraightLineProgram ℤ (Fin n) Unit 0) (x : Fin n → ℤ)
    (m : ℕ) : Bool :=
  decide (value c (fun i ↦ (x i : ZMod m)) = 0)

/-- **Gatewise modular reduction and perfect completeness.** For a one-output integer circuit,
its formal polynomial is its evaluation on the $n$ indeterminates. At any integer tuple $x$
the test accepts precisely when the modulus divides the integer evaluation of that polynomial.
In particular an identically zero polynomial always passes, for every positive modulus.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4 and integer discussion, pp. 14–15;
§2.5, Problem 2.4(2), p. 41: the exercise asks to prove co-RP membership. Here modular
acceptance is identified with divisibility of the evaluated formal polynomial, yielding perfect
completeness only. -/
public theorem accepts_iff (c : StraightLineProgram ℤ (Fin n) Unit 0) (x : Fin n → ℤ) (m : ℕ) :
    let p := value c (X : Fin n → MvPolynomial (Fin n) ℤ)
    (accepts c x m = true ↔ (m : ℤ) ∣ eval x p) ∧ (p = 0 → accepts c x m = true) := by
  intro p
  have hv : eval x p = value c x := by
    simpa [p, value, eval_X] using map_value (eval x) c X
  have hm : ((value c x : ℤ) : ZMod m) = value c (fun i ↦ (x i : ZMod m)) := by
    simpa [value] using map_value (Int.castRingHom (ZMod m)) c x
  have he : accepts c x m = true ↔ (m : ℤ) ∣ eval x p := by
    rw [accepts, decide_eq_true_eq, ← hm, ZMod.intCast_zmod_eq_zero_iff_dvd, hv]
  exact ⟨he, fun hz ↦ he.mpr (by simp [hz])⟩

private lemma int_run (x : Fin n → ℤ) (p : Prog n r) (v : Fin r → ℤ) :
    interpret x p v = (p.run x v).ret () := by
  have hop {k} (w : Fin k → ℤ) (a : Op n k) : readOp x w a = a.evaluate x w := by cases a <;> rfl
  induction p with
  | ret o => exact hop v (o ())
  | step g rest ih =>
    have hg : perform x v g = g.evaluate x v := by
      cases g <;> simp [perform, ArithmeticGate.evaluate, hop]
    rw [interpret, hg, ih]; rfl

/-- **Agreement with integer execution.** For any integer straight-line program with one
output, input tuple $x$ and modulus $m$, running the zero test gatewise modulo $m$ gives the
same Boolean answer as reducing the result of ordinary integer execution at the end.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, integer discussion, pp. 14–15,
and §2.5, Problem 2.4, p. 41: testing evaluation modulo a sampled integer motivates the test;
gatewise reduction is proved equivalent to reducing the final straight-line value. -/
public theorem accepts_run (c : StraightLineProgram ℤ (Fin n) Unit 0) (x : Fin n → ℤ) (m : ℕ) :
    accepts c x m = decide ((((c.run x Fin.elim0).ret () : ℤ) : ZMod m) = 0) := by
  have h := map_value (Int.castRingHom (ZMod m)) c x
  change ((value c x : ℤ) : ZMod m) = value c (fun i ↦ (x i : ZMod m)) at h
  rw [accepts, ← h, value, int_run]

private def literal : Op n r → ℕ
  | .constant z => z.natAbs
  | _ => 0
private def gateMax : Gate n r → ℕ
  | .add a b | .sub a b | .mul a b => max (literal a) (literal b)

/-- **Maximum literal magnitude.** In an integer program with $n$ inputs and $r$ earlier
registers, count literals used in the remaining gates and in the output operand. Return the
largest absolute value of these constants, or zero if there are none.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, circuit evaluation discussion, pp. 14–15:
the book notes potentially large integer values. The maximum absolute literal, including the
output operand and default zero, is a bound defined here for the finite growth argument. -/
public def literalMax : {r : ℕ} → StraightLineProgram ℤ (Fin n) Unit r → ℕ
  | _, .ret o => literal (o ())
  | _, .step g rest => max (gateMax g) (literalMax rest)

private lemma degree_bound (p : Prog n r) (v : Fin r → MvPolynomial (Fin n) ℤ) (d : ℕ)
    (hd : 0 < d) (hv : ∀ j, (v j).totalDegree ≤ d) :
    (interpret X p v).totalDegree ≤ d * 2 ^ p.length := by
  have hop {k d} (w : Fin k → MvPolynomial (Fin n) ℤ) (hd : 0 < d) (hw : ∀ j, (w j).totalDegree ≤ d)
      (a : Op n k) : (readOp X w a).totalDegree ≤ d := by
    cases a with
    | constant c =>
      change (MvPolynomial.C c : MvPolynomial (Fin n) ℤ).totalDegree ≤ d; rw [totalDegree_C]; omega
    | input i => change (X i : MvPolynomial (Fin n) ℤ).totalDegree ≤ d; rw [totalDegree_X]; omega
    | node i => exact hw i
  induction p generalizing d with
  | ret o => simpa [interpret, StraightLineProgram.length] using hop v hd hv (o ())
  | step g rest ih =>
    have hal (a b : Op n _) := (max_le (hop v hd hv a) (hop v hd hv b)).trans (Nat.le_add_right d d)
    have hg : (perform X v g).totalDegree ≤ d+d := by
      cases g with
      | add a b => exact (totalDegree_add ..).trans (hal a b)
      | sub a b => exact (totalDegree_sub ..).trans (hal a b)
      | mul a b => exact (totalDegree_mul ..).trans (Nat.add_le_add (hop v hd hv a) (hop v hd hv b))
    have h := ih (Fin.snoc v (perform X v g)) (d+d) (by omega) (fun j ↦
      Fin.lastCases (by simpa using hg)
        (fun a ↦ by simpa using (hv a).trans (Nat.le_add_right d d)) j)
    exact h.trans_eq (by simp [StraightLineProgram.length, pow_succ]; ring)

private lemma magnitude (x : Fin n → ℤ) (p : Prog n r) (v : Fin r → ℤ) (H : ℕ) (hH : 2 ≤ H)
    (hc : literalMax p ≤ H) (hx : ∀ i, (x i).natAbs ≤ H) (hv : ∀ j, (v j).natAbs ≤ H) :
    (interpret x p v).natAbs ≤ H ^ (2 ^ p.length) := by
  have hop {k B} (w : Fin k → ℤ) (hw : ∀ j, (w j).natAbs ≤ B) (hx : ∀ i, (x i).natAbs ≤ B)
      (a : Op n k) (ha : literal a ≤ B) : (readOp x w a).natAbs ≤ B := by
    cases a <;> first | exact ha | apply hx | apply hw
  induction p generalizing H with
  | ret o => simpa [interpret, StraightLineProgram.length] using hop v hv hx (o ()) hc
  | step g rest ih =>
    have h₁ : gateMax g ≤ H := le_trans (le_max_left ..) hc
    have h₂ : literalMax rest ≤ H := le_trans (le_max_right ..) hc
    have hB : H ≤ H^2 := by nlinarith
    have bounds (a b : Op n _) (h : max (literal a) (literal b) ≤ H) :=
      And.intro (hop v hv hx a (le_trans (le_max_left ..) h))
        (hop v hv hx b (le_trans (le_max_right ..) h))
    have hg : (perform x v g).natAbs ≤ H^2 := by
      cases g with
      | add a b => exact (Int.natAbs_add_le ..).trans ((Nat.add_le_add
          (bounds a b h₁).1 (bounds a b h₁).2).trans (by nlinarith))
      | sub a b => exact (Int.natAbs_sub_le ..).trans ((Nat.add_le_add
          (bounds a b h₁).1 (bounds a b h₁).2).trans (by nlinarith))
      | mul a b => exact (Int.natAbs_mul ..).le.trans (Nat.mul_le_mul
          (bounds a b h₁).1 (bounds a b h₁).2 |>.trans_eq (sq H).symm)
    have h := ih (Fin.snoc v (perform x v g)) (H^2) (by omega) (h₂.trans hB)
      (fun i ↦ (hx i).trans hB) (fun j ↦ Fin.lastCases (by simpa using hg)
        (fun a ↦ by simpa using (hv a).trans hB) j)
    exact h.trans_eq (by rw [← pow_mul, StraightLineProgram.length, pow_succ'])

/-- **Degree and value growth through shared gates.** For an integer circuit with $g$ steps,
its formal output degree is at most $2^g$. If $H≥2$ bounds all literal magnitudes and all
input magnitudes at $x$, the integer output has absolute value at most $H^{2^g}$. Constants
and input reads are not counted as steps; repeated squaring is permitted.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, pp. 14–15:
the book notes exponential degree and potentially large evaluated values for circuits. Here g
shared arithmetic gates give degree ≤2^g and magnitude ≤H^(2^g) when H≥2 bounds inputs and
literals; reads are not gates. -/
public theorem growth (c : StraightLineProgram ℤ (Fin n) Unit 0) {H : ℕ} (hH : 2 ≤ H)
    (hc : literalMax c ≤ H) (x : Fin n → ℤ) (hx : ∀ i, (x i).natAbs ≤ H) :
    (value c (X : Fin n → MvPolynomial (Fin n) ℤ)).totalDegree ≤ 2 ^ c.length ∧
      (value c x).natAbs ≤ H ^ (2 ^ c.length) := by
  exact ⟨by simpa [value] using degree_bound c Fin.elim0 1 (by decide) (fun j ↦ j.elim0),
    magnitude x c Fin.elim0 H hH hc hx (fun j ↦ j.elim0)⟩

/-- **Counting bad prime divisors among sampled moduli.** For any nonzero integer $v$ and
any finite pool $U$ of natural moduli, at most $\lfloor\log_2 |v|\rfloor$ primes in $U$ divide
$v$. Nonprime moduli are not presumed to detect or to miss the value.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.4(1), p. 41:
the exercise asks for an asymptotic chance of modular detection. Here the auxiliary bound is at
most floor(log₂|v|) distinct bad primes in any finite pool for nonzero v, with no claim for
individual composites. -/
public theorem bad_primes (v : ℤ) (hv : v ≠ 0) (U : Finset ℕ) :
    ((U.filter Nat.Prime).filter fun p : ℕ ↦ (p : ℤ) ∣ v).card ≤ Nat.log 2 v.natAbs := by
  let A := v.natAbs.primeFactors
  have hs : ((U.filter Nat.Prime).filter fun p : ℕ ↦ (p : ℤ) ∣ v) ⊆ A := by
    intro p hp
    obtain ⟨h, hd⟩ := mem_filter.mp hp
    exact Nat.mem_primeFactors.mpr ⟨(mem_filter.mp h).2, by
      simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr hd, Int.natAbs_ne_zero.mpr hv⟩
  apply (card_le_card hs).trans (Nat.le_log_of_pow_le (by decide) ?_)
  calc
    2 ^ A.card = ∏ _p ∈ A, 2 := (prod_const ..).symm
    _ ≤ ∏ p ∈ A, p := prod_le_prod fun p hp ↦ (Nat.mem_primeFactors.mp hp).1.two_le
    _ ≤ _ := Nat.le_of_dvd (Int.natAbs_pos.mpr hv) (Nat.prod_primeFactors_dvd _)

/-- **Detection probability for an independent uniform point and modulus.** Draw each of the
$n$ coordinates uniformly from a nonempty finite integer set $S$ and, independently, draw a
modulus uniformly from a nonempty finite pool $U$ of positive integers. The result is the
fraction of pairs for which the gatewise modular test rejects the polynomial identity.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4, p. 14,
and §2.5, Problem 2.4, p. 41: the book uses a random point and asks for modular detection; here
probability is an exact finite fraction for independent uniform coordinates and a uniform
modulus drawn from a specified pool. -/
@[expose] public def detection (c : StraightLineProgram ℤ (Fin n) Unit 0) (S : Finset ℤ)
    (U : Finset ℕ) : ℚ :=
  let G := Fintype.piFinset fun _ : Fin n ↦ S
  (((G ×ˢ U).filter fun z ↦ accepts c z.1 z.2 = false).card : ℚ) / (G.card * U.card)

/-- **Finite one-sided modular identity test.** Let a straight-line program of $g$ arithmetic
steps have nonzero integer output polynomial $p$ of degree $d$. A nonempty sampling set $S$
and all literal magnitudes are bounded in absolute value by $H≥2$. In a nonempty finite pool
$U$ of positive moduli let $P$ be its number of primes and $L=\lfloor\log_2(H^{2^g})\rfloor$.
The rejection probability on independent uniform draws is at least
$(1-d/|S|)\max(0,P-L)/|U|$. The prime count is for the pool, not a restriction on the draw.
Positivity of the moduli matches the source's setting; the proof does not use it.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.1, Lemma 2.4, p. 14;
§2.5, Problem 2.4, p. 41: the exercise asks for an asymptotic modular test. Here Schwartz–Zippel
and a finite bad-prime count give (1−d/|S|)max(0,P−L)/|U| for a uniform draw from the whole
pool, with L=floor(log₂(H^(2^g))); no prime-density or running-time theorem. -/
public theorem soundness (c : StraightLineProgram ℤ (Fin n) Unit 0) {H : ℕ} (hH : 2 ≤ H)
    (hc : literalMax c ≤ H) (S : Finset ℤ) (hs : S.Nonempty) (hx : ∀ a ∈ S, a.natAbs ≤ H)
    (U : Finset ℕ) (hu : U.Nonempty) (_hpos : ∀ a ∈ U, 0 < a)
    (hn : value c (X : Fin n → MvPolynomial (Fin n) ℤ) ≠ 0) :
    let p := value c (X : Fin n → MvPolynomial (Fin n) ℤ)
    let L := Nat.log 2 (H ^ (2 ^ c.length))
    (1 - (p.totalDegree : ℚ) / S.card) * (((U.filter Nat.Prime).card - L : ℕ) : ℚ) / U.card ≤
      detection c S U := by
  intro p L
  let G := Fintype.piFinset fun _ : Fin n ↦ S
  let T := G.filter fun x ↦ eval x p ≠ 0
  let A := (U.filter Nat.Prime).card - L
  have hg : G.card = S.card ^ n := Fintype.card_piFinset_const S n
  have hG : (0 : ℚ) < G.card := by rw [hg]; have := card_pos.mpr hs; positivity
  have hU : (0 : ℚ) < U.card := by exact_mod_cast card_pos.mpr hu
  have hSZ : 1 - (p.totalDegree : ℚ) / S.card ≤ (T.card : ℚ) / G.card := by
    have hz := schwartz_zippel_totalDegree hn S
    have hz' : ((G.filter fun x ↦ eval x p = 0).card : ℚ) / (S.card : ℚ)^n ≤
        (p.totalDegree : ℚ) / S.card := by exact_mod_cast hz
    rw [← Nat.cast_pow, ← hg] at hz'
    have hsplit := card_filter_add_card_filter_not (s := G) (fun x ↦ eval x p = 0)
    change _ + T.card = G.card at hsplit
    have hr : ((G.filter fun x ↦ eval x p = 0).card : ℚ) + T.card = G.card := by
      exact_mod_cast hsplit
    apply (le_div_iff₀ hG).mpr
    have := (div_le_iff₀ hG).mp hz'; linarith
  have hgood (x) (hxt : x ∈ T) : A ≤ (U.filter fun m ↦ accepts c x m = false).card := by
    obtain ⟨hxg, hv⟩ := mem_filter.mp hxt
    let v := eval x p
    have he : v = value c x := by simpa only [p, eval_X] using map_value (eval x) c X
    have hval := (growth c hH hc x (fun i ↦ hx _ (Fintype.mem_piFinset.mp hxg i))).2
    have hbad := (bad_primes v hv U).trans (Nat.log_mono_right (he ▸ hval))
    have hpart := card_filter_add_card_filter_not (s := U.filter Nat.Prime)
      (fun m : ℕ ↦ (m : ℤ) ∣ v)
    apply le_trans (b := ((U.filter Nat.Prime).filter fun m : ℕ ↦ ¬(m : ℤ) ∣ v).card)
      (by dsimp [A, L]; omega)
    apply card_le_card
    intro m hm
    obtain ⟨h₁, h₂⟩ := mem_filter.mp hm
    exact mem_filter.mpr ⟨(mem_filter.mp h₁).1,
      Bool.eq_false_iff.mpr (fun he ↦ h₂ ((accepts_iff c x m).1.mp he))⟩
  let B := ((G ×ˢ U).filter fun z ↦ accepts c z.1 z.2 = false).card
  have hcnt : T.card * A ≤ B := calc
    _ = ∑ _x ∈ T, A := by simp
    _ ≤ ∑ x ∈ T, (U.filter fun m ↦ accepts c x m = false).card := sum_le_sum hgood
    _ ≤ ∑ x ∈ G, (U.filter fun m ↦ accepts c x m = false).card :=
      sum_le_sum_of_subset_of_nonneg (filter_subset ..) (by simp)
    _ = B := by simp only [B, card_filter, sum_product]
  change _ * (A : ℚ) / U.card ≤ (B : ℚ) / (G.card * U.card)
  conv_rhs => rw [← div_div]
  apply div_le_div_of_nonneg_right _ hU.le
  apply (mul_le_mul_of_nonneg_right hSZ (Nat.cast_nonneg A)).trans
  rw [div_mul_eq_mul_div]; apply div_le_div_of_nonneg_right _ hG.le
  exact_mod_cast hcnt

/-- **Uniform composite-allowed interval test.** For a nonidentity circuit of $g$ steps, let
$S$ contain at least $2^{g+1}$ integers and let $H≥2$ bound input and literal magnitudes. Draw
the modulus from all integers $1$ through $M>0$. Write $P$ for the primes in that interval
and $L=\lfloor\log_2(H^{2^g})\rfloor$. Detection has probability at least
$\max(0,|P|-L)/(2M)$. This finite estimate leaves the prime count explicit; it does not use
asymptotic prime density or charge for random sampling and arithmetic.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §2.5, Problem 2.4(1)–(2), p. 41;
§2.2.2, Theorem 2.12, p. 19: the exercise asks for Ω(1/log log N) detection from moduli up to
(log N)² and a co-RP proof. Here all moduli 1,…,M are sampled, including composites; |S|≥2^(g+1)
gives the finite bound max(0,P−L)/(2M) without estimating prime density or running time. -/
public theorem interval_test (c : StraightLineProgram ℤ (Fin n) Unit 0) {H M : ℕ} (hH : 2 ≤ H)
    (hc : literalMax c ≤ H) (S : Finset ℤ) (hs : 2 ^ (c.length + 1) ≤ S.card)
    (hx : ∀ a ∈ S, a.natAbs ≤ H) (hm : 0 < M)
    (hn : value c (X : Fin n → MvPolynomial (Fin n) ℤ) ≠ 0) :
    let U := Icc 1 M
    (((U.filter Nat.Prime).card - Nat.log 2 (H ^ (2 ^ c.length)) : ℕ) : ℚ) / (2 * M) ≤
      detection c S U := by
  intro U
  have hs₀ := (Nat.two_pow_pos _).trans_le hs
  have h := soundness c hH hc S (card_pos.mp hs₀) hx U ⟨1, mem_Icc.mpr ⟨le_rfl, hm⟩⟩
    (fun a ha ↦ (mem_Icc.mp ha).1) hn
  rw [show U.card = M by simp [U]] at h
  apply le_trans _ h
  have hd := degree_bound c Fin.elim0 1 (by decide) (fun j ↦ j.elim0)
  rw [one_mul] at hd
  have hd' : (value c (X : Fin n → MvPolynomial (Fin n) ℤ)).totalDegree * 2 ≤ S.card :=
    (Nat.mul_le_mul_right _ hd).trans (by simpa only [pow_succ] using hs)
  have he : ((value c (X : Fin n → MvPolynomial (Fin n) ℤ)).totalDegree : ℚ) / S.card ≤ 1 / 2 :=
    (div_le_div_iff₀ (by exact_mod_cast hs₀) (by norm_num)).mpr (by
      rw [one_mul]; exact_mod_cast hd')
  rw [← div_div]; apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg M)
  nlinarith [mul_nonneg (show (0 : ℚ) ≤ 1 / 2 - _ from sub_nonneg.mpr he)
    (Nat.cast_nonneg ((U.filter Nat.Prime).card - Nat.log 2 (H ^ (2 ^ c.length))) : (0 : ℚ) ≤ _)]

end Cslib.Complexity.Algebraic.ModularCircuitIdentity
