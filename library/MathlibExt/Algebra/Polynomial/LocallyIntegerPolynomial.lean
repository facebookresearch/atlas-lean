/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import MathlibExt.Algebra.Polynomial.FactorialEvalBound
import Mathlib.Algebra.Order.Ring.Abs
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.Polynomial.CauchyBound
import Mathlib.Data.Int.Interval
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Locally integer polynomial functions

A function on a set of integers is locally integer polynomial if it agrees with an integer
polynomial on every finite subset. Such a function vanishes everywhere if it has infinitely
many zeros. If its absolute value is bounded by $C|x|^d$ at infinitely many inputs, for a real
constant $C$ and a natural number $d$, it agrees everywhere with an integer polynomial. So does a
function in $\mathrm{LIP}(\mathbb{Z})$ with $|f(x)| < (2|x| - 1)!/2^{2|x| - 1}$ for all but
finitely many $x \in \mathbb{Z}$. On an infinite set $U \subseteq \mathbb{Z}$, a function in
$\mathrm{LIP}(U)$ that satisfies a nonzero polynomial equation over $\mathbb{Z}[x]$ agrees on $U$
with an integer polynomial. For any `τ : ℕ → ℝ` tending to infinity,
there is a non-polynomial locally integer polynomial function on `ℤ` with
$|f(x)| < |x|^{\tau(|x|)}$ on an infinite set. Here we use the positive endpoints of the
successive intervals in the construction as the points with small values.

## References

* Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025), Article A41,
  pp. 1–16, Definition 1, Lemmas 1, 3 and 4, Example 2, Theorems 2, 3 (pp. 5–6),
  5, 6 (p. 7) and 7 (p. 8), and Corollary 3 (p. 6).
  https://math.colgate.edu/~integers/z41/z41.pdf
* `MathlibExt.Algebra.Polynomial.LowDegreeInterpolant`, `mem_lifts_of_degree_lt_of_eval_eq`:
  the same monic-remainder argument preserves evaluation at the interpolation nodes.
* `MathlibExt.Algebra.Polynomial.FactorialEvalBound`: Borisov's Lemma 5, used for Theorem 7.
-/

open Polynomial
open scoped NNReal

namespace MetaMathlibExt

@[expose] public section

/-- **The ring $\mathrm{LIP}(U)$ of locally integer polynomial functions.** For
$U \subseteq \mathbb{Z}$, $\mathrm{LIP}(U)$ is the subring of the ring of all functions
$U \to \mathbb{Z}$ (with pointwise operations) consisting of the functions $f$ such that for
every finite subset $X \subseteq U$ there is a polynomial $p \in \mathbb{Z}[x]$ with $p(x) = f(x)$
for all $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Definition 1 and Lemma 1 (both stated there for infinite $U$). -/
public def lipSubring (U : Set ℤ) : Subring (U → ℤ) where
  carrier := {f | ∀ X : Finset U, ∃ p : ℤ[X], ∀ x ∈ X, p.eval (x : ℤ) = f x}
  mul_mem' := by
    intro f g hf hg X
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p * q, fun x hx => by simp [hp x hx, hq x hx]⟩
  one_mem' := fun _ => ⟨1, by simp⟩
  add_mem' := by
    intro f g hf hg X
    obtain ⟨p, hp⟩ := hf X
    obtain ⟨q, hq⟩ := hg X
    exact ⟨p + q, fun x hx => by simp [hp x hx, hq x hx]⟩
  zero_mem' := fun _ => ⟨0, by simp⟩
  neg_mem' := by
    intro f hf X
    obtain ⟨p, hp⟩ := hf X
    exact ⟨-p, fun x hx => by simp [hp x hx]⟩

/-- **Membership in $\mathrm{LIP}(U)$.** For $U \subseteq \mathbb{Z}$ and $f : U \to \mathbb{Z}$,
$f$ lies in $\mathrm{LIP}(U)$ if and only if for every finite subset $X \subseteq U$ there is a
polynomial $p \in \mathbb{Z}[x]$ with $p(x) = f(x)$ for all $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Definition 1. -/
public theorem mem_lipSubring_iff {U : Set ℤ} {f : U → ℤ} :
    f ∈ lipSubring U ↔ ∀ X : Finset U, ∃ p : ℤ[X], ∀ x ∈ X, p.eval (x : ℤ) = f x :=
  Iff.rfl

/-- **The triangular-number function is not LIP on the integers.** The function
$x \mapsto x(x+1)/2$ on $\mathbb{Z}$ (an integer, since $x(x+1)$ is even) does not belong to
$\mathrm{LIP}(\mathbb{Z})$: no integer polynomial $p$ takes the values $0, 0, 1$ at $-1, 0, 1$,
since $1 - (-1)$ must divide $p(1) - p(-1)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1 and Example 2. -/
public theorem triangular_not_mem_lipSubring_univ :
    (fun x : (Set.univ : Set ℤ) => (x : ℤ) * ((x : ℤ) + 1) / 2) ∉ lipSubring Set.univ := by
  intro h
  obtain ⟨p, hp⟩ := h {⟨-1, trivial⟩, ⟨1, trivial⟩}
  have h1 := hp ⟨1, trivial⟩ (by simp)
  have h2 := hp ⟨-1, trivial⟩ (by simp)
  have hd := Polynomial.sub_dvd_eval_sub (1 : ℤ) (-1) p
  simp only at h1 h2
  rw [h1, h2] at hd
  norm_num at hd

/-- **The evaluation map from $\mathbb{Z}[x]$ to $\mathrm{LIP}(U)$.** For $U \subseteq \mathbb{Z}$,
the evaluation map is the ring homomorphism from $\mathbb{Z}[x]$ to the ring $\mathrm{LIP}(U)$ of
locally integer polynomial functions on $U$ that sends each integer polynomial $p$ to the function
$U \to \mathbb{Z}$, $u \mapsto p(u)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 1. -/
public noncomputable def polynomialToLIP (U : Set ℤ) : ℤ[X] →+* lipSubring U :=
  (RingHom.pi fun u : U => Polynomial.evalRingHom (u : ℤ)).codRestrict (lipSubring U)
    fun p _ => ⟨p, fun _ _ => rfl⟩

/-- **Values of the evaluation map into LIP(U).** For $U \subseteq \mathbb{Z}$, an integer
polynomial $p \in \mathbb{Z}[x]$ and $u \in U$, the image of $p$ under the evaluation map
$\mathbb{Z}[x] \to \mathrm{LIP}(U)$ takes the value $p(u)$ at $u$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 1. -/
@[simp] public theorem polynomialToLIP_apply (U : Set ℤ) (p : ℤ[X]) (u : U) :
    (polynomialToLIP U p : U → ℤ) u = p.eval (u : ℤ) :=
  rfl

/-- **Interpolation polynomial.** Let $X \subseteq \mathbb{Z}$ be finite and
$f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial $f_X \in \mathbb{Q}[x]$ of $f$ on $X$
is the Lagrange interpolation polynomial: the unique polynomial with rational coefficients of
degree less than $|X|$ such that $f_X(x) = f(x)$ for every $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1 and Definition 2. -/
public noncomputable def interpolationPoly (X : Finset ℤ) (f : ℤ → ℤ) : ℚ[X] :=
  Lagrange.interpolate X (fun z : ℤ => (z : ℚ)) fun z => (f z : ℚ)

/-- **The interpolation polynomial agrees with the function on its nodes.** Let
$X \subseteq \mathbb{Z}$ be finite and $f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial
$f_X \in \mathbb{Q}[x]$ of $f$ on $X$ satisfies $f_X(x) = f(x)$ for every $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1. -/
public theorem eval_interpolationPoly {X : Finset ℤ} (f : ℤ → ℤ) {x : ℤ} (hx : x ∈ X) :
    (interpolationPoly X f).eval (x : ℚ) = f x :=
  Lagrange.eval_interpolate_at_node _ (fun _ _ _ _ h => Int.cast_injective h) hx

/-- **Degree bound for the interpolation polynomial.** Let $X \subseteq \mathbb{Z}$ be finite and
$f : \mathbb{Z} \to \mathbb{Z}$. The interpolation polynomial $f_X \in \mathbb{Q}[x]$ of $f$ on $X$
has degree less than $|X|$, where the zero polynomial has degree $-\infty$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Section 1. -/
public theorem degree_interpolationPoly_lt (X : Finset ℤ) (f : ℤ → ℤ) :
    (interpolationPoly X f).degree < X.card :=
  Lagrange.degree_interpolate_lt _ fun _ _ _ _ h => Int.cast_injective h

/-- **A locally integer polynomial function with infinitely many zeros is zero.** Let
$U \subseteq \mathbb{Z}$ and let $f : U \to \mathbb{Z}$ lie in the ring $\mathrm{LIP}(U)$ of
locally integer polynomial functions on $U$. If $f(x) = 0$ for infinitely many $x \in U$, then
$f(x) = 0$ for every $x \in U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 3 (`integers-2025-A41-lem-3`). -/
public theorem lip_eq_zero_of_infinite_zeros {U : Set ℤ} {f : U → ℤ}
    (hf : f ∈ lipSubring U) (h : {x : U | f x = 0}.Infinite) : f = 0 := by
  funext m
  have hfin := (Set.finite_Icc ((m : ℤ) - |f m|) (m + |f m|)).preimage
    (Subtype.val_injective (p := (· ∈ U))).injOn
  obtain ⟨x, hx, hfar⟩ := h.exists_notMem_finite hfin
  change f x = 0 at hx
  change ¬ ((m : ℤ) - |f m| ≤ x ∧ (x : ℤ) ≤ m + |f m|) at hfar
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf {m, x}
  have hdvd := Polynomial.sub_dvd_eval_sub (m : ℤ) x p
  rw [hp m (by simp), hp x (by simp), hx, sub_zero] at hdvd
  apply Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr hdvd)
  rw [lt_abs]
  omega

/-- **Locally integer polynomial functions on an infinite set form a domain.** For every infinite
$U \subseteq \mathbb{Z}$, the ring $\mathrm{LIP}(U)$ of locally integer polynomial functions
$U \to \mathbb{Z}$ is an integral domain.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 4 (`integers-2025-A41-lem-4`). -/
public theorem lipSubring_isDomain {U : Set ℤ} (hU : U.Infinite) :
    IsDomain (lipSubring U) := by
  have := hU.to_subtype
  refine (isDomain_iff_noZeroDivisors_and_nontrivial _).mpr ⟨⟨?_⟩, inferInstance⟩
  intro f g hfg
  have hcover : (Set.univ : Set U) ⊆ {x | f.val x = 0} ∪ {x | g.val x = 0} := by
    intro x _
    exact mul_eq_zero.mp (congrArg (fun h : lipSubring U => h.val x) hfg)
  obtain hf | hg := Set.infinite_union.mp (Set.infinite_univ.mono hcover)
  · exact Or.inl (Subtype.ext (lip_eq_zero_of_infinite_zeros f.property hf))
  · exact Or.inr (Subtype.ext (lip_eq_zero_of_infinite_zeros g.property hg))

/-- **Units of $\mathrm{LIP}(U)$.** For every infinite set $U \subseteq \mathbb{Z}$, the only
units of the ring $\mathrm{LIP}(U)$ of locally integer polynomial functions on $U$ are the
constant functions $1$ and $-1$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Lemma 4 (`integers-2025-A41-lem-4`). -/
public theorem lipSubring_units_eq {U : Set ℤ} (hU : U.Infinite)
    (u : (lipSubring U)ˣ) : u = 1 ∨ u = -1 := by
  have := lipSubring_isDomain hU
  have hsq : (u : lipSubring U) * u = 1 := by
    apply Subtype.ext
    funext x
    exact Int.isUnit_mul_self
      (u.isUnit.map ((Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype))
  exact (mul_self_eq_one_iff.mp hsq).imp Units.ext Units.ext

/-- **LIP functions with infinitely many prime values are irreducible.** Let
$U \subseteq \mathbb{Z}$, and write $\mathrm{LIP}(U)$ for the ring of locally integer polynomial
functions on $U$: the functions $U \to \mathbb{Z}$ whose restriction to every finite subset of $U$
agrees with a polynomial with integer coefficients. Let $f \in \mathrm{LIP}(U)$. If $|f(x)|$ is a
prime number for infinitely many $x \in U$, then $f$ is irreducible in the ring $\mathrm{LIP}(U)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 2 (`integers-2025-A41-thm-2`). -/
public theorem irreducible_of_infinite_prime_values {U : Set ℤ} (f : lipSubring U)
    (h : {x : U | ((f : U → ℤ) x).natAbs.Prime}.Infinite) : Irreducible f := by
  constructor
  · intro hf
    obtain ⟨x, hx⟩ := h.nonempty
    exact (Int.prime_iff_natAbs_prime.mpr hx).not_isUnit
      (hf.map ((Pi.evalRingHom (fun _ : U => ℤ) x).comp (lipSubring U).subtype))
  · intro g k hfg
    have hcover : {x : U | (f.val x).natAbs.Prime} ⊆
        {x | IsUnit (g.val x)} ∪ {x | IsUnit (k.val x)} := by
      intro x hx
      exact (Int.prime_iff_natAbs_prime.mpr hx).irreducible.isUnit_or_isUnit
        (congrArg (fun a : lipSubring U => a.val x) hfg)
    have unit_of_infinite (a : lipSubring U) (ha : {x | IsUnit (a.val x)}.Infinite) :
        IsUnit a := by
      have hz : a * a - 1 = 0 := by
        apply Subtype.ext
        apply lip_eq_zero_of_infinite_zeros (a * a - 1).property
        exact ha.mono fun x hx => sub_eq_zero.mpr (Int.isUnit_mul_self hx)
      exact IsUnit.of_mul_eq_one a (sub_eq_zero.mp hz)
    exact (Set.infinite_union.mp (h.mono hcover)).imp (unit_of_infinite g) (unit_of_infinite k)

private theorem abs_intCast_eval_le (p : ℤ[X]) {d : ℕ} (hp : p.natDegree ≤ d)
    {x : ℤ} (hx : 1 ≤ |(x : ℝ)|) :
    |((p.eval x : ℤ) : ℝ)| ≤ (∑ i ∈ p.support, |(p.coeff i : ℝ)|) * |(x : ℝ)| ^ d := by
  rw [eval_eq_sum, sum_def, Int.cast_sum, Finset.sum_mul]
  simp only [Int.cast_mul, Int.cast_pow]
  calc
    _ ≤ ∑ i ∈ p.support, |(p.coeff i : ℝ) * (x : ℝ) ^ i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ _ := by
      refine Finset.sum_le_sum fun i hi => ?_
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hx ((le_natDegree_of_mem_supp i hi).trans hp)) (abs_nonneg _)

/-- The remainder of `q : ℤ[X]` modulo the monic nodal polynomial of the nodes `v u`, `u ∈ S`,
has degree less than `|S|` and takes the same value as `q` at every node `v u`, `u ∈ S`. -/
private theorem modByMonic_nodal_degree_lt_and_eval_eq {ι : Type*} (S : Finset ι) (v : ι → ℤ)
    (q : ℤ[X]) : (q %ₘ Lagrange.nodal S v).degree < S.card ∧
      ∀ u ∈ S, (q %ₘ Lagrange.nodal S v).eval (v u) = q.eval (v u) :=
  ⟨(degree_modByMonic_lt q Lagrange.nodal_monic).trans_eq Lagrange.degree_nodal, fun u hu => by
    simp [modByMonic_eq_sub_mul_div, Lagrange.eval_nodal_at_node hu]⟩

/-- **A LIP function bounded by $C|x|^d$ infinitely often is a polynomial.** Let
$U \subseteq \mathbb{Z}$, let $C$ be a real number and $d \ge 0$ an integer, and let
$f \in \mathrm{LIP}(U)$. If $|f(x)| \le C|x|^d$ for infinitely many $x \in U$, then there is a
polynomial $p \in \mathbb{Z}[x]$ with $f(x) = p(x)$ for all $x \in U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 3 (`integers-2025-A41-thm-3`). -/
public theorem mem_range_polynomialToLIP_of_bound {U : Set ℤ} (C : ℝ) (d : ℕ)
    (f : lipSubring U)
    (h : {x : U | |(((f : U → ℤ) x : ℤ) : ℝ)| ≤ C * |((x : ℤ) : ℝ)| ^ d}.Infinite) :
    f ∈ (polynomialToLIP U).range := by
  classical
  obtain ⟨S, -, hS⟩ := h.exists_subset_card_eq (d + 1)
  let N := Lagrange.nodal S (fun u : U => (u : ℤ))
  have hdeg (q : ℤ[X]) := (modByMonic_nodal_degree_lt_and_eval_eq S Subtype.val q).1
  have hrem (q : ℤ[X]) := (modByMonic_nodal_degree_lt_and_eval_eq S Subtype.val q).2
  obtain ⟨p₀, hp₀⟩ := mem_lipSubring_iff.mp f.property S
  let p := p₀ %ₘ N
  have hpdeg : p.natDegree ≤ d := by
    by_cases hp : p = 0
    · simp [hp]
    · have hd := hdeg p₀
      rw [hS, ← natDegree_lt_iff_degree_lt hp] at hd
      exact Nat.lt_succ_iff.mp hd
  -- Any local witness at the fixed nodes and one extra point has the same remainder.
  have hdvd (x : U) : N.eval (x : ℤ) ∣ f.val x - p.eval (x : ℤ) := by
    obtain ⟨q, hq⟩ := mem_lipSubring_iff.mp f.property (insert x S)
    have heq : q %ₘ N = p :=
      eq_of_degrees_lt_of_eval_index_eq S Subtype.val_injective.injOn (hdeg q) (hdeg p₀)
        fun u hu => (hrem q u hu).trans <| (hq u (Finset.mem_insert_of_mem hu)).trans <|
          (hp₀ u hu).symm.trans (hrem p₀ u hu).symm
    have heval := congrArg (eval (x : ℤ)) (modByMonic_add_div q N)
    rw [eval_add, heq, eval_mul, hq x (Finset.mem_insert_self _ _)] at heval
    exact ⟨(q /ₘ N).eval (x : ℤ), by rw [← heval, add_sub_cancel_left]⟩
  let B : ℝ := ∑ u ∈ S, |((u : ℤ) : ℝ)|
  let K : ℝ := ∑ i ∈ p.support, |(p.coeff i : ℝ)|
  obtain ⟨M, hM⟩ := exists_nat_gt (max 1 (max (2 * B) ((2 : ℝ) ^ (d + 1) * (C + K))))
  let small : Set U := Subtype.val ⁻¹' Set.Icc (-(M : ℤ)) (M : ℤ)
  have hsmall : small.Finite := (Set.finite_Icc _ _).preimage Subtype.val_injective.injOn
  let g := f - polynomialToLIP U p
  have hg : {x : U | g.val x = 0}.Infinite := by
    refine (h.sdiff hsmall).mono ?_
    intro x hx
    have hfx : |(f.val x : ℝ)| ≤ C * |((x : ℤ) : ℝ)| ^ d := hx.1
    have hxM : (M : ℝ) < |((x : ℤ) : ℝ)| := by
      have hxM' : (M : ℤ) < |(x : ℤ)| := lt_of_not_ge fun hle => hx.2 (abs_le.mp hle)
      exact_mod_cast hxM'
    let t : ℝ := |((x : ℤ) : ℝ)|
    have hlarge : max 1 (max (2 * B) ((2 : ℝ) ^ (d + 1) * (C + K))) < t := hM.trans hxM
    have ht : 1 ≤ t := (le_max_left _ _).trans hlarge.le
    have hB : 2 * B ≤ t := (le_max_left _ _).trans ((le_max_right _ _).trans hlarge.le)
    have hC : (2 : ℝ) ^ (d + 1) * (C + K) < t :=
      (le_max_right _ _).trans_lt ((le_max_right _ _).trans_lt hlarge)
    have ht0 : 0 < t := zero_lt_one.trans_le ht
    have hlower : (t / 2) ^ (d + 1) ≤ |((N.eval (x : ℤ) : ℤ) : ℝ)| := by
      rw [Lagrange.eval_nodal, Int.cast_prod, Finset.abs_prod, ← hS, ← Finset.prod_const]
      refine Finset.prod_le_prod₀ (fun _ _ => by positivity) fun u hu => ?_
      rw [Int.cast_sub]
      have huB : |((u : ℤ) : ℝ)| ≤ B :=
        Finset.single_le_sum (f := fun u : U => |((u : ℤ) : ℝ)|) (fun _ _ => abs_nonneg _) hu
      have htri := abs_add_le (((x : ℤ) : ℝ) - ((u : ℤ) : ℝ)) ((u : ℤ) : ℝ)
      rw [sub_add_cancel] at htri
      change t ≤ _ at htri
      linarith
    have hgap : (C + K) * t ^ d < (t / 2) ^ (d + 1) := by
      rw [div_pow, lt_div_iff₀ (by positivity : 0 < (2 : ℝ) ^ (d + 1)), pow_succ t]
      calc
        _ = ((2 : ℝ) ^ (d + 1) * (C + K)) * t ^ d := by ring
        _ < t * t ^ d := mul_lt_mul_of_pos_right hC (pow_pos ht0 _)
        _ = _ := mul_comm _ _
    have hlt : |((f.val x - p.eval (x : ℤ) : ℤ) : ℝ)| < |((N.eval (x : ℤ) : ℤ) : ℝ)| := by
      rw [Int.cast_sub]
      calc
        _ ≤ |(f.val x : ℝ)| + |((p.eval (x : ℤ) : ℤ) : ℝ)| := by
          simpa only [sub_zero, zero_sub, abs_neg] using
            (abs_sub_le (f.val x : ℝ) 0 ((p.eval (x : ℤ) : ℤ) : ℝ))
        _ ≤ (C + K) * t ^ d := by
          rw [add_mul]
          exact add_le_add hfx (abs_intCast_eval_le p hpdeg ht)
        _ < _ := hgap.trans_le hlower
    have hz := Int.eq_zero_of_abs_lt_dvd ((abs_dvd _ _).mpr (hdvd x)) (by exact_mod_cast hlt)
    change f.val x - (polynomialToLIP U p).val x = 0
    simpa only [polynomialToLIP_apply] using hz
  refine ⟨p, (sub_eq_zero.mp ?_).symm⟩
  exact Subtype.ext (lip_eq_zero_of_infinite_zeros g.property hg)

/-- **$\mathbb{Z}[x]$ is algebraically closed in $\mathrm{LIP}(U)$.** Let $U \subseteq \mathbb{Z}$
be infinite, and map each $p \in \mathbb{Z}[x]$ to the function $u \mapsto p(u)$ in
$\mathrm{LIP}(U)$. Let $f \in \mathrm{LIP}(U)$ and let $Q$ be a nonzero polynomial with
coefficients in $\mathbb{Z}[x]$ such that $Q(f) = 0$ in $\mathrm{LIP}(U)$, where the
coefficients of $Q$ are mapped into $\mathrm{LIP}(U)$ in this way. Then there is
$p \in \mathbb{Z}[x]$ with $f(u) = p(u)$ for all $u \in U$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Corollary 3 (`integers-2025-A41-cor-3`). -/
public theorem mem_range_polynomialToLIP_of_isAlgebraic {U : Set ℤ} (hU : U.Infinite)
    (f : lipSubring U) (q : Polynomial ℤ[X]) (hq : q ≠ 0)
    (hf : q.eval₂ (polynomialToLIP U) f = 0) : f ∈ (polynomialToLIP U).range := by
  classical
  -- Uniform degree and coefficient bounds for the integer polynomials making up `q`.
  let I := Finset.range (q.natDegree + 1)
  let d := I.sup fun i => (q.coeff i).natDegree
  let c (i : ℕ) : ℝ := ∑ j ∈ (q.coeff i).support, |((q.coeff i).coeff j : ℝ)|
  let K : ℝ := ∑ i ∈ I, c i
  have hc (i : ℕ) : 0 ≤ c i := Finset.sum_nonneg fun _ _ => abs_nonneg _
  have hK : 0 ≤ K := Finset.sum_nonneg fun i _ => hc i
  -- Specialize only where the leading coefficient survives and the input has absolute value ≥ 1.
  let bad : Set ℤ := {x | q.leadingCoeff.IsRoot x} ∪ {0}
  have hbad : bad.Finite := (finite_setOfPred_isRoot (leadingCoeff_ne_zero.mpr hq)).union
    (Set.finite_singleton 0)
  have := hU.to_subtype
  apply mem_range_polynomialToLIP_of_bound (K + 1) d f
  refine (Set.infinite_univ.sdiff (hbad.preimage Subtype.val_injective.injOn)).mono ?_
  intro u hu
  have hul : q.leadingCoeff.eval (u : ℤ) ≠ 0 := fun hz => hu.2 (Or.inl hz)
  have hu0 : (u : ℤ) ≠ 0 := fun hz => hu.2 (Or.inr hz)
  have one_le_abs_cast {z : ℤ} (hz : z ≠ 0) : 1 ≤ |(z : ℝ)| := by
    exact_mod_cast Int.one_le_abs hz
  let x : ℝ := |((u : ℤ) : ℝ)|
  have hx : 1 ≤ x := one_le_abs_cast hu0
  let e := (Int.castRingHom ℝ).comp (evalRingHom (u : ℤ))
  let p := q.map e
  have hlead : e q.leadingCoeff ≠ 0 := by
    simpa [e] using hul
  have hpn : p.natDegree = q.natDegree := natDegree_map_of_leadingCoeff_ne_zero e hlead
  have hpl : p.leadingCoeff = e q.leadingCoeff := leadingCoeff_map_of_leadingCoeff_ne_zero e hlead
  have hp : p ≠ 0 := leadingCoeff_ne_zero.mp (hpl ▸ hlead)
  let g := (Int.castRingHom ℝ).comp
    ((Pi.evalRingHom (fun _ : U => ℤ) u).comp (lipSubring U).subtype)
  have hcomp : g.comp (polynomialToLIP U) = e := by
    apply RingHom.ext
    intro r
    change ((polynomialToLIP U r).val u : ℝ) = ((r.eval (u : ℤ) : ℤ) : ℝ)
    rw [polynomialToLIP_apply]
  have hroot : p.IsRoot (f.val u : ℝ) := by
    have h := congrArg g hf
    rw [hom_eval₂, hcomp, map_zero] at h
    exact (eval_map e _).trans h
  let B : ℝ≥0 := ⟨K * x ^ d, mul_nonneg hK (pow_nonneg (abs_nonneg _) _)⟩
  have hsup : (Finset.range p.natDegree).sup (fun i => ‖p.coeff i‖₊) ≤ B := by
    apply Finset.sup_le
    intro i hi
    have hiI : i ∈ I := Finset.mem_range.mpr
      ((Finset.mem_range.mp hi).trans_le (by rw [hpn]; omega))
    apply NNReal.coe_le_coe.mp
    change ‖p.coeff i‖ ≤ K * x ^ d
    rw [show p.coeff i = e (q.coeff i) from coeff_map e i, Real.norm_eq_abs]
    change |(((q.coeff i).eval (u : ℤ) : ℤ) : ℝ)| ≤ K * x ^ d
    have hdeg : (q.coeff i).natDegree ≤ d :=
      Finset.le_sup (f := fun j => (q.coeff j).natDegree) hiI
    calc
      _ ≤ c i * x ^ d := abs_intCast_eval_le (q.coeff i) hdeg hx
      _ ≤ _ := mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun j _ => hc j) hiI)
        (pow_nonneg (abs_nonneg _) _)
  have hden : 1 ≤ ‖p.leadingCoeff‖₊ := by
    apply NNReal.coe_le_coe.mp
    change (1 : ℝ) ≤ ‖p.leadingCoeff‖
    rw [hpl, Real.norm_eq_abs]
    exact one_le_abs_cast hul
  have hC : p.cauchyBound ≤ B + 1 := by
    unfold cauchyBound
    exact add_le_add ((div_le_self (by positivity) hden).trans hsup) le_rfl
  have hfu : ‖(f.val u : ℝ)‖ ≤ ((B + 1 : ℝ≥0) : ℝ) :=
    NNReal.coe_le_coe.mpr ((hroot.norm_lt_cauchyBound hp).le.trans hC)
  rw [NNReal.coe_add, NNReal.coe_one, Real.norm_eq_abs] at hfu
  change |(f.val u : ℝ)| ≤ (K + 1) * x ^ d
  rw [add_mul, one_mul]
  exact hfu.trans (add_le_add le_rfl (one_le_pow₀ hx))

/-- **$\mathrm{LIP}(\mathbb{Z})$ is closed under the discrete derivative.** If $f$ lies in
$\mathrm{LIP}(\mathbb{Z})$, the ring of locally integer polynomial functions
$\mathbb{Z} \to \mathbb{Z}$, then so does the function $x \mapsto f(x) - f(x - 1)$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 5 (`integers-2025-A41-thm-5`). -/
public theorem lip_univ_sub_shift {f : ↥(Set.univ : Set ℤ) → ℤ}
    (hf : f ∈ lipSubring Set.univ) :
    (fun x => f x - f ⟨(x : ℤ) - 1, Set.mem_univ _⟩) ∈ lipSubring Set.univ := by
  rw [mem_lipSubring_iff]
  intro S
  let shift (x : (Set.univ : Set ℤ)) : (Set.univ : Set ℤ) :=
    ⟨(x : ℤ) - 1, Set.mem_univ _⟩
  obtain ⟨p, hp⟩ := mem_lipSubring_iff.mp hf (S ∪ S.image shift)
  refine ⟨p - p.comp (X - C 1), ?_⟩
  intro x hx
  have hshift : shift x ∈ S ∪ S.image shift :=
    Finset.mem_union_right _ (Finset.mem_image_of_mem shift hx)
  rw [eval_sub, eval_comp, eval_sub, eval_X, eval_C, hp x (Finset.mem_union_left _ hx)]
  exact congrArg (f x - ·) (hp (shift x) hshift)

end

open Filter

private theorem factorialRatio_step (d : ℕ) :
    ((d + 1).factorial : ℚ) / 2 ^ (d + 1) = (d + 1 : ℚ) / 2 * (d.factorial : ℚ) / 2 ^ d := by
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, pow_succ]
  ring

private theorem factorialRatio_mono :
    MonotoneOn (fun d : ℕ ↦ (d.factorial : ℚ) / 2 ^ d) (Set.Ici 1) := by
  apply monotoneOn_of_le_add_one Set.ordConnected_Ici
  intro d _ hd _
  have hd' : (1 : ℚ) ≤ d := by exact_mod_cast (show 1 ≤ d from hd)
  rw [factorialRatio_step, mul_div_assoc]
  exact le_mul_of_one_le_left (div_nonneg (Nat.cast_nonneg _) (by positivity))
    (by linarith)

private theorem le_factorialRatio {d : ℕ} (hd : 2 ≤ d) :
    (d : ℚ) / 4 ≤ (d.factorial : ℚ) / 2 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num [Nat.factorial]
  | succ d hd ih =>
    have hd' : (2 : ℚ) ≤ d := by exact_mod_cast hd
    rw [factorialRatio_step, mul_div_assoc, Nat.cast_succ]
    calc
      _ ≤ (d + 1 : ℚ) / 2 * (d / 4) := by nlinarith
      _ ≤ _ := mul_le_mul_of_nonneg_left ih (by positivity)

/-- **LIP functions on $\mathbb{Z}$ below the factorial bound are polynomials.** Let $f$ lie in
$\mathrm{LIP}(\mathbb{Z})$, the ring of locally integer polynomial functions
$\mathbb{Z} \to \mathbb{Z}$. If $|f(x)| < (2|x| - 1)!/2^{2|x| - 1}$ for all but finitely many
$x \in \mathbb{Z}$, then there is a polynomial $p \in \mathbb{Z}[x]$ with $f(x) = p(x)$ for all
$x \in \mathbb{Z}$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 7 (`integers-2025-A41-thm-7`). -/
public theorem mem_range_polynomialToLIP_of_factorial_bound
    (f : lipSubring (Set.univ : Set ℤ))
    (h : ∀ᶠ x : ℤ in cofinite,
      |((((f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, Set.mem_univ x⟩ : ℤ)) : ℚ)| <
        ((2 * x.natAbs - 1).factorial : ℚ) / 2 ^ (2 * x.natAbs - 1)) :
    f ∈ (polynomialToLIP Set.univ).range := by
  classical
  let e : ℤ ↪ ↥(Set.univ : Set ℤ) :=
    ⟨fun x ↦ ⟨x, Set.mem_univ x⟩, fun _ _ h ↦ congrArg Subtype.val h⟩
  let S (n : ℕ) := (Finset.Icc (-(n : ℤ)) (n : ℤ)).map e
  have hmem (n : ℕ) (x : ↥(Set.univ : Set ℤ)) : x ∈ S n ↔ -(n : ℤ) ≤ (x : ℤ) ∧ (x : ℤ) ≤ n := by
    obtain ⟨x, hx⟩ := x
    change e x ∈ S n ↔ _
    simp only [S, Finset.mem_map, e.injective.eq_iff, exists_eq_right, Finset.mem_Icc]
  have hcard (n : ℕ) : (S n).card = 2 * n + 1 := by
    change ((Finset.Icc (-(n : ℤ)) (n : ℤ)).map e).card = _
    rw [Finset.card_map, Int.card_Icc]
    omega
  have hinterp (n : ℕ) : ∃ p : ℤ[X], p.degree < (S n).card ∧
      ∀ x ∈ S n, p.eval (x : ℤ) = (f : ↥(Set.univ : Set ℤ) → ℤ) x := by
    obtain ⟨q, hq⟩ := mem_lipSubring_iff.mp f.property (S n)
    have hrem := modByMonic_nodal_degree_lt_and_eval_eq (S n) Subtype.val q
    exact ⟨q %ₘ Lagrange.nodal (S n) Subtype.val, hrem.1,
      fun x hx ↦ (hrem.2 x hx).trans (hq x hx)⟩
  choose p hpdeg hpeval using hinterp
  let value (x : ℤ) : ℚ := |(((f : ↥(Set.univ : Set ℤ) → ℤ) (e x) : ℤ) : ℚ)|
  let bad : Set ℤ := {x | ¬ (value x < ((2 * x.natAbs - 1).factorial : ℚ) / 2 ^ (2 * x.natAbs - 1))}
  have hbad : (insert 0 bad).Finite := (eventually_cofinite.mp h).insert 0
  obtain ⟨K, hK⟩ := (hbad.image value).bddAbove
  obtain ⟨M, hM⟩ := exists_nat_gt (max 2 (4 * K))
  have hM2 : 2 ≤ M := by
    have h₂ := (le_max_left 2 (4 * K)).trans_lt hM
    exact_mod_cast h₂.le
  have hMK : K < (M : ℚ) / 4 := by linarith [(le_max_right 2 (4 * K)).trans_lt hM]
  -- A degree d interpolant has a sample of size at least d!/2^d on d+1 centred nodes.
  have hbound (n : ℕ) : (p n).degree < M := by
    by_contra! hlarge
    have hp0 : p n ≠ 0 := by
      intro hz
      simp [hz] at hlarge
    let d := (p n).natDegree
    have hd : (p n).degree = d := degree_eq_natDegree hp0
    have hMd : M ≤ d := by exact_mod_cast hd ▸ hlarge
    have hd2n : d ≤ 2 * n := by
      have hh := hpdeg n
      rw [hcard, hd] at hh
      exact Nat.le_of_lt_succ (by exact_mod_cast hh)
    let t : ℤ := -(↑(d / 2) : ℤ)
    let q : ℤ[X] := (p n).comp (X + C t)
    have hqd : q.degree = d := by
      rw [degree_eq_natDegree ((comp_X_add_C_ne_zero_iff).mpr hp0),
        natDegree_comp, natDegree_X_add_C, mul_one]
    obtain ⟨j, hj, hval⟩ := exists_factorial_div_two_pow_le_abs_eval q d hqd
    have hj' : j ≤ d := Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    let x : ℤ := (j : ℤ) + t
    have hxd : 2 * x.natAbs - 1 ≤ d := by
      dsimp [x, t]
      omega
    have hx : e x ∈ S n := by
      rw [hmem]
      change -(n : ℤ) ≤ x ∧ x ≤ n
      dsimp [x, t]
      omega
    have heq : q.eval (j : ℤ) = (f : ↥(Set.univ : Set ℤ) → ℤ) (e x) := by
      change ((p n).comp (X + C t)).eval (j : ℤ) = _
      rw [eval_comp, eval_add, eval_X, eval_C]
      exact hpeval n (e x) hx
    rw [heq] at hval
    have hv : value x < (d.factorial : ℚ) / 2 ^ d := by
      by_cases hxb : x ∈ insert 0 bad
      · exact ((hK (Set.mem_image_of_mem value hxb)).trans_lt hMK).trans_le
          ((div_le_div_of_nonneg_right (by exact_mod_cast hMd : (M : ℚ) ≤ d) (by norm_num)).trans
            (le_factorialRatio (hM2.trans hMd)))
      · have hg : value x < ((2 * x.natAbs - 1).factorial : ℚ) / 2 ^ (2 * x.natAbs - 1) :=
          not_not.mp (fun hb ↦ hxb (Set.mem_insert_of_mem _ hb))
        have hx0 : x ≠ 0 := fun hx0 ↦ hxb (hx0 ▸ Set.mem_insert 0 bad)
        have hn0 : 0 < x.natAbs := Int.natAbs_pos.mpr hx0
        exact hg.trans_le (factorialRatio_mono (a := 2 * x.natAbs - 1) (b := d)
          (by change 1 ≤ 2 * x.natAbs - 1; omega) (show 1 ≤ d from by omega) hxd)
    exact (not_lt_of_ge hval) hv
  -- The degree bound makes every larger interpolant agree with the one on [-M,M].
  refine ⟨p M, Subtype.ext (funext fun x ↦ ?_)⟩
  let n := max M (x : ℤ).natAbs
  have hMn : M ≤ n := le_max_left _ _
  have hsub : S M ⊆ S n := by
    intro y hy
    rw [hmem] at hy ⊢
    omega
  have hMd : (M : WithBot ℕ) ≤ ↑(S M).card := by
    rw [hcard]
    exact_mod_cast (show M ≤ 2 * M + 1 by omega)
  have heq : p M = p n :=
    eq_of_degrees_lt_of_eval_index_eq (S M) Subtype.val_injective.injOn
      ((hbound M).trans_le hMd) ((hbound n).trans_le hMd)
      fun y hy ↦ (hpeval M y hy).trans (hpeval n y (hsub hy)).symm
  rw [polynomialToLIP_apply, heq]
  apply hpeval n
  rw [hmem]
  have hx : (x : ℤ).natAbs ≤ n := le_max_right _ _
  omega

/-- **Stability of sums of nodal polynomials.** For an increasing family `s` of finite node sets
and a map `v` into a commutative ring, once a node `x` belongs to `s m`, the sum of the first `m`
nodal polynomials at `v x` has the same value as the sum of the first `n` for every `n ≥ m`. -/
public theorem eval_sum_range_nodal_eq_of_mem {ι R : Type*} [CommRing R]
    {s : ℕ → Finset ι} (hs : Monotone s) (v : ι → R)
    {m n : ℕ} (hmn : m ≤ n) {x : ι} (hx : x ∈ s m) :
    (∑ i ∈ Finset.range n, Lagrange.nodal (s i) v).eval (v x) =
      (∑ i ∈ Finset.range m, Lagrange.nodal (s i) v).eval (v x) := by
  simp only [eval_finsetSum]
  symm
  refine Finset.sum_subset (Finset.range_mono hmn) fun i _ hi => ?_
  exact Lagrange.eval_nodal_at_node (hs (Nat.le_of_not_lt (hi ∘ Finset.mem_range.mpr)) hx)

open Filter in
private theorem exists_growth_radii (τ : ℕ → ℝ) (hτ : Tendsto τ atTop atTop) :
    ∃ r : ℕ → ℕ, StrictMono r ∧ 2 ≤ r 0 ∧ ∀ n, 4 * (r n : ℝ) + 4 < τ (r (n + 1)) := by
  have h (a : ℕ) : ∃ N, ∀ b ≥ N, 4 * (a : ℝ) + 4 < τ b :=
    eventually_atTop.mp (hτ.eventually (eventually_gt_atTop _))
  choose N hN using h
  let r (n : ℕ) : ℕ := Nat.rec 2 (fun _ a => max (a + 1) (N a)) n
  refine ⟨r, strictMono_nat_of_lt_succ ?_, le_rfl, fun n => hN (r n) _ (le_max_right _ _)⟩
  intro n
  exact (Nat.lt_succ_self _).trans_le (le_max_left _ _)

open Filter in
/-- **Non-polynomial LIP functions on the integers that are small on an infinite set.** Let
$\tau : \mathbb{N} \to \mathbb{R}$ with $\tau(n) \to +\infty$ as $n \to \infty$. Write
$\mathrm{LIP}(\mathbb{Z})$ for the ring of locally integer polynomial functions on $\mathbb{Z}$:
the functions $\mathbb{Z} \to \mathbb{Z}$ whose restriction to every finite subset of $\mathbb{Z}$
agrees with a polynomial with integer coefficients. Then there is $f \in \mathrm{LIP}(\mathbb{Z})$
that is not of the form $x \mapsto p(x)$ for any $p \in \mathbb{Z}[x]$, together with an infinite
set $X \subseteq \mathbb{Z}$ such that $|f(x)| < |x|^{\tau(|x|)}$ for every $x \in X$.

Source: Alexander Borisov, *Locally Integer Polynomial Functions*, INTEGERS 25 (2025),
Article A41, Theorem 6 (`integers-2025-A41-thm-6`). -/
public theorem exists_lip_univ_not_polynomial_lt_rpow (τ : ℕ → ℝ)
    (hτ : Tendsto τ atTop atTop) :
    ∃ f : lipSubring (Set.univ : Set ℤ), f ∉ (polynomialToLIP Set.univ).range ∧
      ∃ X : Set ℤ, X.Infinite ∧ ∀ x ∈ X,
        |(((f : ↥(Set.univ : Set ℤ) → ℤ) ⟨x, Set.mem_univ x⟩ : ℤ) : ℝ)| <
          |(x : ℝ)| ^ τ x.natAbs := by
  classical
  obtain ⟨r, hr, hr0, hτr⟩ := exists_growth_radii τ hτ
  have hindex (n : ℕ) : n + 2 ≤ r n := by
    induction n with
    | zero => exact hr0
    | succ n ih =>
      have hs : r n < r (n + 1) := hr (Nat.lt_succ_self n)
      omega
  let nodes (n : ℕ) := Finset.Icc (-(r n : ℤ)) (r n : ℤ)
  have hmem (n : ℕ) (x : ℤ) : x ∈ nodes n ↔ x.natAbs ≤ r n := by
    change x ∈ Finset.Icc (-(r n : ℤ)) (r n : ℤ) ↔ _
    rw [Finset.mem_Icc]
    omega
  have hmono : Monotone nodes := fun i j hij x hx =>
    (hmem j x).mpr ((hmem i x).mp hx |>.trans (hr.monotone hij))
  have hcard (n : ℕ) : (nodes n).card = 2 * r n + 1 := by
    change (Finset.Icc (-(r n : ℤ)) (r n : ℤ)).card = _
    rw [Int.card_Icc]
    omega
  let q (n : ℕ) : ℤ[X] := Lagrange.nodal (nodes n) id
  let pSum (n : ℕ) : ℤ[X] := ∑ i ∈ Finset.range n, q i
  let g (x : ℤ) : ℤ := (pSum x.natAbs).eval x
  -- The truncation at `x.natAbs` and any other sufficient truncation agree.
  have hcut (n : ℕ) (x : ℤ) (hx : x.natAbs ≤ r n) : (pSum n).eval x = g x := by
    have hn := eval_sum_range_nodal_eq_of_mem hmono id (le_max_left n x.natAbs) ((hmem n x).mpr hx)
    have ha := eval_sum_range_nodal_eq_of_mem hmono id (le_max_right n x.natAbs)
      ((hmem x.natAbs x).mpr (by have := hindex x.natAbs; omega))
    exact hn.symm.trans ha
  let f : lipSubring (Set.univ : Set ℤ) := ⟨fun x => g x, mem_lipSubring_iff.mpr (by
    intro S
    let radius (x : (Set.univ : Set ℤ)) := (x : ℤ).natAbs
    refine ⟨pSum (S.sup radius), fun x hx => hcut _ x ?_⟩
    exact (Finset.le_sup (f := radius) hx).trans (by have := hindex (S.sup radius); omega))⟩
  refine ⟨f, ?_, ?_⟩
  · rintro ⟨p, hp⟩
    have hdegree (n : ℕ) : (pSum (n + 1)).natDegree ≤ 2 * r n + 1 := by
      apply natDegree_sum_le_of_forall_le
      intro i hi
      have hil := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      have := hr.monotone hil
      change (Lagrange.nodal (nodes i) id).natDegree ≤ _
      rw [Lagrange.natDegree_nodal, hcard]
      omega
    -- Enough nodes in the next interval would force equality with every large truncation.
    have heq (n : ℕ) (hn : p.natDegree ≤ n) : p = pSum (n + 1) := by
      apply eq_of_natDegree_lt_card_of_eval_eq' _ _ (nodes (n + 1))
      · intro x hx
        calc
          p.eval x = g x := by
            simpa only [polynomialToLIP_apply] using congrArg
              (fun F : lipSubring (Set.univ : Set ℤ) => F.val ⟨x, Set.mem_univ x⟩) hp
          _ = (pSum (n + 1)).eval x := (hcut _ _ ((hmem _ _).mp hx)).symm
      · rw [hcard]
        have := hdegree n
        have := hindex (n + 1)
        have hs : r n < r (n + 1) := hr (Nat.lt_succ_self n)
        exact max_lt (by omega) (by omega)
    let k := p.natDegree
    have he := (heq (k + 1) (Nat.le_succ k)).symm.trans (heq k le_rfl)
    have hstep : pSum (k + 1 + 1) = pSum (k + 1) + q (k + 1) := Finset.sum_range_succ _ _
    rw [hstep] at he
    exact Lagrange.nodal_ne_zero (add_left_cancel (he.trans (add_zero _).symm))
  · let point (n : ℕ) : ℤ := r (n + 1)
    have hpoint : StrictMono point := fun i j hij => by
      change (r (i + 1) : ℤ) < (r (j + 1) : ℤ)
      exact_mod_cast (hr (Nat.succ_lt_succ hij))
    refine ⟨Set.range point, Set.infinite_range_of_injective hpoint.injective, ?_⟩
    rintro _ ⟨n, rfl⟩
    let x : ℝ := r (n + 1)
    have hx : 2 ≤ x := by
      change (2 : ℝ) ≤ (r (n + 1) : ℝ)
      exact_mod_cast (show 2 ≤ r (n + 1) from by have := hindex (n + 1); omega)
    have hcount : ((n + 1 : ℕ) : ℝ) ≤ x := by
      change ((n + 1 : ℕ) : ℝ) ≤ (r (n + 1) : ℝ)
      exact_mod_cast (show n + 1 ≤ r (n + 1) from by have := hindex (n + 1); omega)
    have hcut' := hcut (n + 1) (point n) (by simp [point])
    change |(g (point n) : ℝ)| < |(point n : ℝ)| ^ τ (point n).natAbs
    rw [← hcut']
    have hcast : (point n : ℝ) = x := Int.cast_natCast _
    have habs : (point n).natAbs = r (n + 1) := Int.natAbs_natCast _
    rw [hcast, abs_of_nonneg (by positivity : 0 ≤ x), habs]
    -- Each linear factor is at most `2x ≤ x²` in absolute value.
    have hterm (i : ℕ) (hi : i ≤ n) : |(((q i).eval (point n) : ℤ) : ℝ)| ≤ x ^ (4 * r n + 2) := by
      have hix : (r i : ℝ) ≤ x := by
        change (r i : ℝ) ≤ (r (n + 1) : ℝ)
        exact_mod_cast (hr.monotone (hi.trans (Nat.le_succ n)))
      change |(((Lagrange.nodal (nodes i) id).eval (point n) : ℤ) : ℝ)| ≤ _
      rw [Lagrange.eval_nodal, Int.cast_prod, Finset.abs_prod]
      calc
        _ ≤ (x ^ (2 : ℕ)) ^ (nodes i).card := by
          rw [← Finset.prod_const]
          apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
          intro j hj
          have hj' : -(r i : ℤ) ≤ j ∧ j ≤ (r i : ℤ) := Finset.mem_Icc.mp hj
          have hjlo : -(r i : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj'.1
          have hjhi : (j : ℝ) ≤ (r i : ℝ) := by exact_mod_cast hj'.2
          rw [id_eq, Int.cast_sub, hcast, abs_of_nonneg (sub_nonneg.mpr (hjhi.trans hix))]
          nlinarith
        _ ≤ x ^ (4 * r n + 2) := by
          rw [← pow_mul, hcard]
          apply pow_le_pow_right₀ (by linarith)
          have := hr.monotone hi
          omega
    calc
      _ ≤ ∑ i ∈ Finset.range (n + 1), |(((q i).eval (point n) : ℤ) : ℝ)| := by
        simp only [pSum, eval_finsetSum, Int.cast_sum]
        exact Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i ∈ Finset.range (n + 1), x ^ (4 * r n + 2) :=
        Finset.sum_le_sum fun i hi => hterm i (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi))
      _ = ((n + 1 : ℕ) : ℝ) * x ^ (4 * r n + 2) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ x ^ (2 : ℕ) * x ^ (4 * r n + 2) :=
        mul_le_mul_of_nonneg_right (hcount.trans (by nlinarith)) (by positivity)
      _ = x ^ (4 * r n + 4) := by rw [← pow_add]; congr 1; omega
      _ < x ^ τ (r (n + 1)) := by
        rw [← Real.rpow_natCast]
        exact Real.rpow_lt_rpow_of_exponent_lt (by linarith) (by push_cast; exact hτr n)

end MetaMathlibExt
