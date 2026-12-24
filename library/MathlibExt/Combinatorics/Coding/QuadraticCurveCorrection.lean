/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.InformationTheory.Hamming
public import Mathlib.RingTheory.Polynomial.DegreeLT
public import Mathlib.Algebra.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

/-!
# Unique local correction along random quadratic curves

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273. The problem asks for unique local
decoding below one half by a positive margin, with polynomial running time at sufficiently small
relative degree. The construction and the argument are those of P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3 and
Appendices A–B, which the book's chapter notes (§7.9, p. 281) cite for this problem. The
explicit constants are given here; no implementation-time bound is asserted. -/

public section

namespace Coding.QuadraticCorrection

open Finset Polynomial
variable {F : Type*} [Field F] {m : ℕ}
private abbrev Pt (F : Type*) (m : ℕ) := Fin m → F

/-- **Parameterized quadratic curve.**
Let the alphabet be a field. From target $x$ and directions $(a,b)$ evaluate $x+ta+t^2b$ at the
field parameter $t$. No condition excludes zero, equal or dependent direction vectors.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3 (the
sampling scheme $D_{\hat\alpha,\hat\beta}$ and its properties 1 and 2). -/
@[expose] def point (x : Fin m → F) (R : (Fin m → F) × (Fin m → F)) (t : F) (j : Fin m) :=
  x j + R.1 j * t + R.2 j * t ^ 2

private noncomputable abbrev coordinate (x a b : F) : F[X] := C x + X * C a + X ^ 2 * C b

/-- **Pullback of a Reed–Muller message.**
Let the alphabet be a field. Substitute the $m$ coordinate quadratics of the sampled curve into
the formal multivariate polynomial. The result is a polynomial in the curve parameter, not
merely its value table.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; the exercise concerns total-degree
messages. P. Gemmell and M. Sudan, *Highly resilient correctors for polynomials*, Inform.
Process. Lett. 43 (1992), 169–174, §3. -/
noncomputable def pull (P : MvPolynomial (Fin m) F) (x : Fin m → F)
    (R : (Fin m → F) × (Fin m → F)) : F[X] :=
  MvPolynomial.eval₂ C (fun i ↦ coordinate (x i) (R.1 i) (R.2 i)) P

/-- **Evaluation and doubled degree.**
For any field and any two directions, the restricted polynomial evaluates at $t$ to the message
at the curve point. Its natural degree is at most twice the total degree; constants and the zero
polynomial are included.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3 (the
sampling scheme $D_{\hat\alpha,\hat\beta}$ and its properties 1 and 2). -/
theorem pull_spec (P : MvPolynomial (Fin m) F) (x : Fin m → F) (R : (Fin m → F) × (Fin m → F)) :
    (∀ t, (pull P x R).eval t = MvPolynomial.eval (point x R t) P) ∧
      (pull P x R).natDegree ≤ 2 * P.totalDegree := by
  classical
  constructor
  · intro t; rw [pull, MvPolynomial.eval₂_eq, MvPolynomial.eval_eq]
    simp [coordinate, point, eval_finsetSum, eval_prod]
  · rw [pull, MvPolynomial.eval₂_eq]; apply natDegree_sum_le_of_forall_le; intro s hs
    apply (natDegree_C_mul_le ..).trans; apply (natDegree_prod_le ..).trans
    calc _ ≤ ∑ j ∈ s.support, s j * 2 := by
            apply sum_le_sum; intro j _; rw [natDegree_pow]; apply Nat.mul_le_mul_left
            apply natDegree_add_le_of_degree_le
            · apply natDegree_add_le_of_degree_le
              · simp
              · exact (natDegree_mul_le ..).trans (by simp)
            · exact (natDegree_mul_le ..).trans (by simp)
      _ ≤ _ := by
        rw [← sum_mul, mul_comm 2]; exact Nat.mul_le_mul_right _ (MvPolynomial.le_totalDegree hs)

private noncomputable def pool (F : Type*) [Field F] [Fintype F] (D : ℕ) : Finset F[X] :=
  univ.map ((degreeLTEquiv F (D + 1)).symm.toEmbedding.trans (Function.Embedding.subtype _))
private lemma mem_pool [Fintype F] (D : ℕ) (p : F[X]) : p ∈ pool F D ↔ p.natDegree ≤ D := by
  classical
  have he : p ∈ pool F D ↔ p ∈ degreeLT F (D + 1) := by
    constructor
    · intro H; obtain ⟨a, _, rfl⟩ := mem_map.mp H; exact ((degreeLTEquiv F (D + 1)).symm a).property
    · intro H; refine mem_map.mpr ⟨degreeLTEquiv F (D + 1) ⟨p, H⟩, mem_univ _, ?_⟩; simp
  rw [he, mem_degreeLT]; by_cases hp : p = 0
  · simp [hp]
  · rw [← natDegree_lt_iff_degree_lt hp]; omega

/-- **Nearest univariate word on nonzero parameters.**
Let the alphabet be a finite field of order $q$. Among the finite coefficient vectors of
polynomials of degree at most $D$, choose one minimizing Hamming distance to the supplied table
on field units. Ties outside the proven unique radius are arbitrary. Exhaustive minimization
does not certify efficient decoding.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.7, p. 273;
a unique decoder is requested. This finite nearest-polynomial selector is used instead of
asserting a fast implementation. -/
noncomputable def nearest [Fintype F] [DecidableEq F] (D : ℕ) (v : Fˣ → F) : F[X] :=
  ((pool F D).exists_min_image (fun p ↦ hammingDist v (fun t : Fˣ ↦ p.eval (t : F)))
    ⟨0, (mem_pool D 0).mpr (by simp)⟩).choose

private lemma near_spec [Fintype F] [DecidableEq F] (D : ℕ) (v : Fˣ → F) (p : F[X])
    (hp : p.natDegree ≤ D)
    (h : 2 * hammingDist v (fun t : Fˣ ↦ p.eval (t : F)) + D < Fintype.card Fˣ) :
    nearest D v = p := by
  let f := nearest D v
  have H := ((pool F D).exists_min_image (fun p ↦ hammingDist v (fun t : Fˣ ↦ p.eval (t : F)))
    ⟨0, (mem_pool D 0).mpr (by simp)⟩).choose_spec
  have hf : f.natDegree ≤ D := (mem_pool D f).mp H.1
  have hh := H.2 p ((mem_pool D p).mpr hp)
  change hammingDist v (fun t : Fˣ ↦ f.eval (t : F)) ≤ _ at hh
  let Z := univ.filter fun t : Fˣ ↦ f.eval (t : F) = p.eval (t : F)
  have hz := card_filter_add_card_filter_not (s := (univ : Finset Fˣ))
    (fun t ↦ f.eval (t : F) = p.eval (t : F))
  have tri := hammingDist_triangle (fun t : Fˣ ↦ f.eval (t : F)) v (fun t : Fˣ ↦ p.eval (t : F))
  rw [hammingDist_comm _ v] at tri
  have he : Z.card + hammingDist (fun t : Fˣ ↦ f.eval (t : F)) (fun t : Fˣ ↦ p.eval (t : F)) =
      Fintype.card Fˣ := by
    simpa only [Z, hammingDist, card_univ, ne_eq] using hz
  exact eq_of_natDegree_lt_card_of_eval_eq f p (f := fun z : Z ↦ (z.val : F))
    (Units.val_injective.comp Subtype.val_injective) (fun z ↦ (mem_filter.mp z.property).2)
    (by rw [Fintype.card_coe]; omega)

/-- **Nonadaptive transcript on the punctured parameter line.**
Let the alphabet be a finite field of order $q$. Store one received symbol for each of the $q-1$
nonzero field parameters in a fixed order. The univariate minimization can then use this vector
without any additional oracle access; it need not know which curve points coincide.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; the requested correction is local.
P. Gemmell and M. Sudan, *Highly resilient correctors for polynomials*, Inform. Process. Lett. 43
(1992), 169–174, §3. -/
noncomputable def transcript [Fintype F] [DecidableEq F] (r : (Fin m → F) → F) (x : Fin m → F)
    (R : (Fin m → F) × (Fin m → F)) : Vector F (Fintype.card Fˣ) :=
  Vector.ofFn fun j ↦ r (point x R ((Fintype.equivFin Fˣ).symm j))

private lemma transcript_at [Fintype F] [DecidableEq F] (r : Pt F m → F) (x : Pt F m)
    (R : Pt F m × Pt F m) (s : Fˣ) :
    (transcript r x R).get (Fintype.equivFin Fˣ s) = r (point x R s) := by
  unfold transcript; change (Vector.ofFn _)[(Fintype.equivFin Fˣ s).val] = _
  simp only [Vector.getElem_ofFn, Fin.eta, Equiv.symm_apply_apply]

/-- **Quadratic-curve unique decoder.**
Let the alphabet be a finite field of order $q$. Query the received table once at the curve
point for each nonzero field parameter. Return the value at zero of the nearest
degree-at-most-$2d$ polynomial. Repeated physical points are permitted, so the number of
distinct coordinates read can be smaller than $q-1$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version, §7.8, Problem 7.7, p. 273;
this decoder is defined here without advice or a list of candidate answers. -/
noncomputable def decode [Fintype F] [DecidableEq F] (d : ℕ) (r : (Fin m → F) → F)
    (x : Fin m → F) (R : (Fin m → F) × (Fin m → F)) :=
  let v := transcript r x R
  (nearest (2 * d) (fun t ↦ v.get (Fintype.equivFin Fˣ t))).eval 0

/-- **Local success from the actual punctured error count.**
Let the alphabet be a finite field of order $q$. For a message of total degree at most $d$, a
particular curve succeeds if twice its number of corrupted nonzero parameters plus $2d$ is
strictly below $q-1$. This condition is on the word along the parameterization, not on a set of
distinct points in its image.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, Appendix A,
Problem 4 and Lemma 6. -/
theorem correct [Fintype F] [DecidableEq F] (d : ℕ) (P : MvPolynomial (Fin m) F)
    (hd : P.totalDegree ≤ d)
    (r : (Fin m → F) → F) (x : Fin m → F) (R : (Fin m → F) × (Fin m → F))
    (h : 2 * (univ.filter (fun t : Fˣ ↦ r (point x R t) ≠ MvPolynomial.eval (point x R t) P)).card +
      2 * d < Fintype.card Fˣ) : decode d r x R = MvPolynomial.eval x P := by
  obtain ⟨ev, deg⟩ := pull_spec P x R
  have H := near_spec (2 * d) (fun t : Fˣ ↦ r (point x R t)) (pull P x R)
    (deg.trans (Nat.mul_le_mul_left 2 hd)) (by simpa only [hammingDist, ev] using h)
  have h0 : point x R 0 = x := by ext i; simp [point]
  simp only [decode, transcript_at, H, ev, h0]

private abbrev Seed (F : Type*) (m : ℕ) := Pt F m × Pt F m
private noncomputable abbrev mean {A : Type*} [Fintype A] (f : A → ℝ) := univ.expect f
private lemma reindex {A : Type*} [Fintype A] (L : A → A) (hinj : Function.Injective L)
    (f : A → ℝ) :
    mean (fun a ↦ f (L a)) = mean f := by
  let E := Equiv.ofBijective L (Finite.injective_iff_bijective.mp hinj)
  simp only [mean, expect_eq_sum_div_card]; exact congrArg (fun z : ℝ ↦ z / _) (Equiv.sum_comp E f)

private lemma marginal [Fintype F] (x : Pt F m) (t : Fˣ) (f : Pt F m → ℝ) :
    mean (fun R ↦ f (point x R t)) = mean f := by
  let L (R : Seed F m) := (point x R t, R.2)
  have inj : Function.Injective L := by
    rintro ⟨a, b⟩ ⟨c, d⟩ h; obtain rfl : b = d := congrArg Prod.snd h
    refine Prod.ext (funext fun i ↦ ?_) rfl
    have H : x i + a i * t + b i * (t : F) ^ 2 = x i + c i * t + b i * (t : F) ^ 2 :=
      congrFun (congrArg Prod.fst h) i
    exact mul_right_cancel₀ t.ne_zero (add_left_cancel (add_right_cancel H))
  have H := reindex L inj (fun z ↦ f z.1)
  calc _ = mean (fun z : Seed F m ↦ f z.1) := H
    _ = _ := by simp [mean, expect_eq_sum_div_card, Fintype.sum_prod_type, Fintype.card_prod,
                  nsmul_eq_mul, ← mul_sum]; field_simp

/-- **A pair of punctured curve samples has uniform product law.**
Let the alphabet be a finite field of order $q$. For distinct nonzero parameters $s,t$, the
ordered evaluations form a uniform pair of ambient points under uniform directions. The
conclusion holds for any target and includes all degenerate curves in the seed space; no
independence across triples is asserted.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3, Claim 1. -/
theorem pair_uniform [Fintype F] (x : Fin m → F) (s t : Fˣ) (hst : s ≠ t)
    (f : ((Fin m → F) × (Fin m → F)) → ℝ) :
    univ.expect (fun R ↦ f (point x R s, point x R t)) = univ.expect f := by
  apply reindex (fun R ↦ (point x R s, point x R t)) _ f
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have lin (u : Fˣ) (hu : point x (a, b) u = point x (c, d) u) (i : Fin m) :
      a i - c i + (b i - d i) * u = 0 := by
    have H := congrFun hu i; dsimp [point] at H
    have Z : (a i - c i + (b i - d i) * u) * u = 0 := by linear_combination H
    exact (mul_eq_zero.mp Z).resolve_right u.ne_zero
  have hs := lin s (congrArg Prod.fst h); have ht := lin t (congrArg Prod.snd h)
  have hb (i : Fin m) : b i = d i := by
    have H : (b i - d i) * ((s : F) - t) = 0 := by linear_combination hs i - ht i
    apply sub_eq_zero.mp ((mul_eq_zero.mp H).resolve_right _)
    exact sub_ne_zero.mpr (fun e ↦ hst (Units.ext e))
  exact Prod.ext (funext fun i ↦ sub_eq_zero.mp (by simpa [hb] using hs i)) (funext hb)

omit [Field F] in
private lemma prodmean [Fintype F] (g : Pt F m → ℝ) :
    mean (fun z : Seed F m ↦ g z.1 * g z.2) = (mean g) ^ 2 := by
  simp only [mean, expect_eq_sum_div_card, Fintype.sum_prod_type, ← mul_sum, ← sum_mul,
    card_univ, Fintype.card_prod, Nat.cast_mul]; ring

/-- **Error variance on the punctured parameter set.**
Let the alphabet be a finite field of order $q$. Let $p$ be the fraction of the ambient space
marked erroneous. Counting marked evaluations with multiplicity on the $N=q-1$ nonzero
parameters, the centered second moment of their count is exactly $Np(1-p)$, even when the curve
revisits a point.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, Appendix B,
proof of Lemma 7. -/
theorem variance [Fintype F] [DecidableEq F] (x : Fin m → F) (E : Finset (Fin m → F)) :
    let p := (E.card : ℝ) / Fintype.card (Fin m → F)
    univ.expect (fun R ↦ (((univ.filter fun t : Fˣ ↦ point x R t ∈ E).card : ℝ) -
      Fintype.card Fˣ * p) ^ 2) = Fintype.card Fˣ * p * (1 - p) := by
  classical
  intro p; let u (y : Pt F m) : ℝ := if y ∈ E then 1 else 0
  let g y := u y - p
  have mu : mean u = p := by simp [mean, expect_eq_sum_div_card, u, p]
  have mg : mean g = 0 := by
    simp only [g, mean, expect_sub_distrib, expect_const univ_nonempty]; linarith
  have square (v : Pt F m) : g v ^ 2 = u v * (1 - 2 * p) + p ^ 2 := by
    dsimp [g, u]; split_ifs <;> ring
  have vg : mean (fun v ↦ g v ^ 2) = p * (1 - p) := by
    simp only [mean, square, expect_add_distrib, ← expect_mul, expect_const univ_nonempty]
    change mean u * _ + _ = _; rw [mu]; ring
  have center (R : Seed F m) : ∑ t : Fˣ, g (point x R t) =
      ((univ.filter fun t : Fˣ ↦ point x R t ∈ E).card : ℝ) - Fintype.card Fˣ * p := by
    simp [g, u, sum_sub_distrib, nsmul_eq_mul]
  have cov (s t : Fˣ) : mean (fun R ↦ g (point x R s) * g (point x R t)) =
      if s = t then p * (1 - p) else 0 := by
    split_ifs with h
    · subst t; simpa only [← sq] using (marginal x s (fun v ↦ g v ^ 2)).trans vg
    · exact (pair_uniform x s t h (fun z ↦ g z.1 * g z.2)).trans
        ((prodmean g).trans (by rw [mg]; norm_num))
  simp only [← center, sq, sum_mul, mul_sum, expect_sum_comm]
  change (∑ s : Fˣ, ∑ t : Fˣ, mean (fun R ↦ g (point x R t) * g (point x R s))) = _
  simp only [cov, sum_ite_eq', mem_univ, ite_true, sum_const, card_univ, nsmul_eq_mul]; ring

open scoped Classical in
/-- **Unique correction with a finite Chebyshev guarantee.**
Let the alphabet be a finite field of order $q$, and write $N=q-1$. Let $P$ have total degree at
most $d$, and let the received word $r$ differ from the evaluation table of $P$ on at most a
$1/2-ε$ fraction of the points of $\mathbb{F}_q^m$. If $Nε>d$, then at every target $x$, over a
uniformly random direction pair $(a,b)\in(\mathbb{F}_q^m)^2$ (degenerate pairs included), the
decoder with degree parameter $d$ outputs a value different from $P(x)$ with probability at most
$N/[4(Nε-d)^2]$. The decoder makes $N$ parameter queries and uses no list-selection advice.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3, Corollary
3 and Theorem 4. The explicit constants are given here. -/
theorem failure_bound [Fintype F] [DecidableEq F] (d : ℕ) (P : MvPolynomial (Fin m) F)
    (hd : P.totalDegree ≤ d) (r : (Fin m → F) → F) (x : Fin m → F) {ε : ℝ}
    (hr : ((univ.filter fun y ↦ r y ≠ MvPolynomial.eval y P).card : ℝ) / Fintype.card (Fin m → F)
      ≤ 1 / 2 - ε) (hg : (d : ℝ) < Fintype.card Fˣ * ε) :
    univ.expect (fun R ↦ if decode d r x R ≠ MvPolynomial.eval x P then (1 : ℝ) else 0) ≤
      Fintype.card Fˣ / (4 * (Fintype.card Fˣ * ε - d) ^ 2) := by
  let N : ℝ := Fintype.card Fˣ
  let E := univ.filter fun y ↦ r y ≠ MvPolynomial.eval y P
  let p : ℝ := E.card / Fintype.card (Pt F m)
  let k (R : Seed F m) : ℕ := (univ.filter fun t : Fˣ ↦ point x R t ∈ E).card
  let gap := N * ε - d
  have hn : 0 ≤ N := Nat.cast_nonneg _; have hg' : 0 < gap := sub_pos.mpr hg
  have hbad (R : Seed F m) (h : decode d r x R ≠ MvPolynomial.eval x P) : gap ≤ k R - N * p := by
    have hc : Fintype.card Fˣ ≤ 2 * k R + 2 * d := by
      by_contra! hlt; apply h; apply correct _ _ hd; simpa [k, E] using hlt
    have hc' : N ≤ 2 * (k R : ℝ) + 2 * d := by dsimp [N]; exact_mod_cast hc
    change p ≤ 1 / 2 - ε at hr; dsimp [gap]; nlinarith only [hc', mul_le_mul_of_nonneg_left hr hn]
  have H := expect_le_expect (s := univ) (f := fun R ↦ (if decode d r x R ≠ MvPolynomial.eval x P
    then (1 : ℝ) else 0) * gap ^ 2) (g := fun R ↦ ((k R : ℝ) - N * p) ^ 2) (fun R _ ↦ by
      split_ifs with h
      · rw [one_mul]; exact pow_le_pow_left₀ hg'.le (hbad R h) _
      · simp only [zero_mul]; positivity)
  rw [← expect_mul] at H
  have v := variance x E
  change mean (fun R ↦ ((k R : ℝ) - N * p) ^ 2) = N * p * (1 - p) at v
  have H' := H.trans_eq v
  change _ ≤ N / (4 * gap ^ 2); rw [le_div_iff₀ (by positivity)]
  nlinarith only [H', mul_nonneg hn (sq_nonneg (p - 1 / 2))]

open scoped Classical in
/-- **Two-thirds success at a positive degree-to-alphabet ratio.**
Let the alphabet be a finite field of order $q$. For $ε>0$, set $γ=\min(ε/4,ε^2/6)$, and let $d$
be a positive integer with $d\le γq$. Let $P$ have total degree at most $d$, and let the received
word $r$ differ from the evaluation table of $P$ on at most a $1/2-ε$ fraction of the points of
$\mathbb{F}_q^m$. Then at every target $x$, over a uniformly random direction pair
$(a,b)\in(\mathbb{F}_q^m)^2$ (degenerate pairs included), the decoder with degree parameter $d$
returns $P(x)$ with probability at least $2/3$. The guarantee is per point, not for one curve at
all points.

Source: Salil P. Vadhan,
[*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012 version, §7.8, Problem 7.7, p. 273; P. Gemmell and M. Sudan, *Highly
resilient correctors for polynomials*, Inform. Process. Lett. 43 (1992), 169–174, §3, Corollary
3 and Theorem 4. The explicit positive-degree constant is given here, and the $q-1$ query
construction establishes the statistical guarantee only. -/
theorem positive_degree [Fintype F] [DecidableEq F] (d : ℕ) (hpos : 0 < d)
    (P : MvPolynomial (Fin m) F)
    (hd : P.totalDegree ≤ d) (r : (Fin m → F) → F) (x : Fin m → F) {ε : ℝ} (he : 0 < ε)
    (hsize : (d : ℝ) ≤ min (ε / 4) (ε ^ 2 / 6) * Fintype.card F)
    (hr : ((univ.filter fun y ↦ r y ≠ MvPolynomial.eval y P).card : ℝ) / Fintype.card (Fin m → F)
      ≤ 1 / 2 - ε) :
    2 / 3 ≤ univ.expect
      (fun R ↦ if decode d r x R = MvPolynomial.eval x P then (1 : ℝ) else 0) := by
  let N : ℝ := Fintype.card Fˣ; let q : ℝ := Fintype.card F
  have hq : q ≤ 2 * N := by
    dsimp [N, q]; exact_mod_cast (show Fintype.card F ≤ 2 * Fintype.card Fˣ by
      rw [Fintype.card_units]; have := Fintype.one_lt_card (α := F); omega)
  have hn : 0 < N := Nat.cast_pos.mpr Fintype.card_pos
  have h0 : 0 ≤ q := Nat.cast_nonneg _
  have ha := hsize.trans (mul_le_mul_of_nonneg_right (min_le_left ..) h0)
  have hb := hsize.trans (mul_le_mul_of_nonneg_right (min_le_right ..) h0)
  have h1 : 2 * d ≤ N * ε := by nlinarith only [ha, mul_le_mul_of_nonneg_right hq he.le]
  have h2 : 3 ≤ N * ε ^ 2 := by
    have hh : (1 : ℝ) ≤ d := by exact_mod_cast hpos
    nlinarith only [hb, hh, mul_le_mul_of_nonneg_right hq (sq_nonneg ε)]
  have hg : 0 < N * ε - d := by nlinarith only [h1, mul_pos hn he]
  have bound := failure_bound d P hd r x hr (sub_pos.mp hg)
  have h3 : N / (4 * (N * ε - d) ^ 2) ≤ 1 / 3 := by
    rw [div_le_iff₀ (by positivity)]
    have h4 := pow_le_pow_left₀ (by positivity : 0 ≤ N * ε / 2)
      (show N * ε / 2 ≤ N * ε - d by linarith) 2
    nlinarith only [mul_le_mul_of_nonneg_left h2 hn.le, h4]
  have comp (R : Seed F m) : (if decode d r x R = MvPolynomial.eval x P then (1 : ℝ) else 0) =
      1 - (if decode d r x R ≠ MvPolynomial.eval x P then 1 else 0) := by
    by_cases H : decode d r x R = MvPolynomial.eval x P <;> simp [H]
  simp only [comp, expect_sub_distrib, expect_const univ_nonempty]; linarith [bound.trans h3]

end Coding.QuadraticCorrection
