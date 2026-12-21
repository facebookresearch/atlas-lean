/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Analysis.FlatLittlewood.Defs
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Data.Finset.Sort

/-!
# Bad runs of grid cells and level crossings

Three ingredients of the proof of the cosine part of the theorem of Balister, Bollobás, Morris,
Sahasrabudhe and Tiba:

* `exists_badFamily`: when bad grid cells stay away from both ends and every seven consecutive
  cells contain a good one, some `BadFamily` covers every bad cell, each of its intervals starting
  at a bad cell after a good one and ending at a good cell.
* `card_le_of_crossings`: if a continuous function has modulus at least $\lambda$ at both ends of
  each of $N$ disjoint intervals and less than $\lambda$ somewhere inside each, and each level
  $\pm\lambda$ is taken at most $D$ times, then $N \le D$.
* `card_level_le`: a cosine polynomial of degree $m \ge 1$ takes each value at most $2m$ times
  on $[0, \pi]$.
-/

@[expose] public section

namespace MathlibExt.Analysis.FlatLittlewood

open Finset

/-- **Bad runs form a bad family.** Let some cell indices $j \in \mathbb{N}$ be called bad, such
that every bad cell $j$ satisfies $100 \le j$ and $2j + 202 \le n$, and among any seven consecutive
cells $j, \ldots, j + 6$ one is not bad. Then there is a bad family for $n$, that is, intervals
$[a_i\pi/n, b_i\pi/n]$, $i < N$, with natural numbers $100 \le a_i < b_i \le a_i + 6$,
$2b_i + 200 \le n$ and $b_i + 1 \le a_j$ for $i < j$, that covers every bad cell $j$, in the sense
that $a_i \le j < b_i$ for some $i$, and such that for every $i$ the cell $a_i$ is bad while the
cells $a_i - 1$ and $b_i$ are not. -/
theorem exists_badFamily (n : ℕ) (bad : ℕ → Prop) (h1 : ∀ j, bad j → 100 ≤ j)
    (h2 : ∀ j, bad j → 2 * j + 202 ≤ n) (h3 : ∀ j, ∃ i ≤ 6, ¬ bad (j + i)) :
    ∃ F : BadFamily n, (∀ j, bad j → ∃ i, F.a i ≤ j ∧ j < F.b i) ∧
      ∀ i, bad (F.a i) ∧ ¬ bad (F.a i - 1) ∧ ¬ bad (F.b i) := by
  classical
  have hex : ∀ s, ∃ i, s < i ∧ ¬ bad i := fun s => by
    obtain ⟨i, -, hi⟩ := h3 (s + 1)
    exact ⟨s + 1 + i, by omega, hi⟩
  let nxt : ℕ → ℕ := fun s => Nat.find (hex s)
  have nxt_spec : ∀ s, s < nxt s ∧ ¬ bad (nxt s) := fun s => Nat.find_spec (hex s)
  have nxt_min : ∀ s i, s < i → i < nxt s → bad i := fun s i hsi hi => by
    by_contra h
    exact Nat.find_min (hex s) hi ⟨hsi, h⟩
  have nxt_le : ∀ s, bad s → nxt s ≤ s + 6 := fun s hs => by
    obtain ⟨i, hi6, hi⟩ := h3 s
    have hi0 : i ≠ 0 := by rintro rfl; exact hi hs
    exact (Nat.find_min' (hex s) ⟨by omega, hi⟩).trans (by omega)
  set S : Finset ℕ := (range n).filter (fun j => bad j ∧ ¬ bad (j - 1)) with hS
  let e := S.orderEmbOfFin rfl
  have mem : ∀ i, e i ∈ S := fun i => S.orderEmbOfFin_mem rfl i
  have memS : ∀ i, bad (e i) ∧ ¬ bad (e i - 1) := fun i => (Finset.mem_filter.1 (mem i)).2
  have last_bad : ∀ s, bad s → bad (nxt s - 1) := fun s hs => by
    rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt (nxt_spec s).1) with h | h
    · rwa [← h]
    · exact nxt_min s _ h (by have := (nxt_spec s).1; omega)
  let F : BadFamily n :=
    { N := S.card
      a := fun i => e i
      b := fun i => nxt (e i)
      a_lt_b := fun i => (nxt_spec _).1
      b_le := fun i => nxt_le _ (memS i).1
      sep := fun i j hij => by
        have hlt : e i < e j := e.strictMono hij
        by_contra hcon
        push Not at hcon
        rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.1 hcon) with h | h
        · apply (memS j).2
          rcases Nat.eq_or_lt_of_le (Nat.le_sub_one_of_lt hlt) with h' | h'
          · rw [← h']; exact (memS i).1
          · exact nxt_min _ _ h' (by omega)
        · exact (nxt_spec (e i)).2 (h ▸ (memS j).1)
      hundred_le := fun i => h1 _ (memS i).1
      le_half := fun i => by
        have := h2 _ (last_bad _ (memS i).1)
        have := (nxt_spec (e i)).1
        omega }
  refine ⟨F, ?_, fun i => ⟨(memS i).1, (memS i).2, (nxt_spec _).2⟩⟩
  intro j hj
  induction j using Nat.strong_induction_on with
  | _ j ih =>
    have hj100 := h1 j hj
    by_cases hprev : bad (j - 1)
    · obtain ⟨i, hai, hbi⟩ := ih (j - 1) (by omega) hprev
      refine ⟨i, by simp only [F] at hai ⊢; omega, ?_⟩
      simp only [F] at hbi ⊢
      rcases Nat.lt_or_eq_of_le (show j ≤ nxt (e i) by omega) with h | h
      · exact h
      · exact absurd (h ▸ hj) (nxt_spec (e i)).2
    · have hjS : j ∈ S := Finset.mem_filter.2 ⟨Finset.mem_range.2 (by have := h2 j hj; omega),
        hj, hprev⟩
      have hrange : j ∈ Set.range e := by
        rw [Finset.range_orderEmbOfFin]; exact hjS
      obtain ⟨i, hi⟩ := hrange
      refine ⟨i, by simp only [F]; omega, ?_⟩
      simp only [F]
      rw [hi]
      exact (nxt_spec j).1

/-- **Counting runs by level crossings.** Let $g$ be continuous and let $[L_i, R_i]$, $i < N$, be
disjoint intervals in $[lo, hi]$, listed in increasing order, with $|g| \ge \lambda$ at both
endpoints of each and $|g| < \lambda$ somewhere inside each. If for each level
$\ell \in \{\lambda, -\lambda\}$ every finite set of points of $[lo, hi]$ where $g = \ell$ has
at most $D$ elements, then $N \le D$. -/
theorem card_le_of_crossings {N D : ℕ} (g : ℝ → ℝ) (hg : Continuous g) (lam lo hi : ℝ)
    (L R : Fin N → ℝ) (hsep : ∀ i j, i < j → R i < L j) (hlo : ∀ i, lo ≤ L i)
    (hhi : ∀ i, R i ≤ hi) (hL : ∀ i, lam ≤ |g (L i)|) (hR : ∀ i, lam ≤ |g (R i)|)
    (hmid : ∀ i, ∃ x, L i ≤ x ∧ x ≤ R i ∧ |g x| < lam)
    (hroots : ∀ (s : Finset ℝ) (ℓ : ℝ), (ℓ = lam ∨ ℓ = -lam) →
      (∀ x ∈ s, lo ≤ x ∧ x ≤ hi ∧ g x = ℓ) → s.card ≤ D) :
    N ≤ D := by
  classical
  -- a crossing on each side of the small point
  have hleft : ∀ i, ∃ y, L i ≤ y ∧ y < (hmid i).choose ∧ (g y = lam ∨ g y = -lam) := by
    intro i
    obtain ⟨hLx, hxR, hx⟩ := (hmid i).choose_spec
    set x := (hmid i).choose
    have hcont : ContinuousOn g (Set.Icc (L i) x) := hg.continuousOn
    rcases le_abs'.1 (hL i) with h | h
    · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hLx hcont
        ⟨h, by have := neg_abs_le (g x); linarith⟩
      refine ⟨y, hy.1, lt_of_le_of_ne hy.2 ?_, Or.inr hgy⟩
      rintro rfl; rw [hgy, abs_neg] at hx; linarith [le_abs_self lam]
    · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' hLx hcont
        ⟨by have := le_abs_self (g x); linarith, h⟩
      refine ⟨y, hy.1, lt_of_le_of_ne hy.2 ?_, Or.inl hgy⟩
      rintro rfl; rw [hgy] at hx; linarith [le_abs_self lam]
  have hright : ∀ i, ∃ y, (hmid i).choose < y ∧ y ≤ R i ∧ (g y = lam ∨ g y = -lam) := by
    intro i
    obtain ⟨hLx, hxR, hx⟩ := (hmid i).choose_spec
    set x := (hmid i).choose
    have hcont : ContinuousOn g (Set.Icc x (R i)) := hg.continuousOn
    rcases le_abs'.1 (hR i) with h | h
    · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc' hxR hcont
        ⟨h, by have := neg_abs_le (g x); linarith⟩
      refine ⟨y, lt_of_le_of_ne hy.1 ?_, hy.2, Or.inr hgy⟩
      rintro rfl; rw [hgy, abs_neg] at hx; linarith [le_abs_self lam]
    · obtain ⟨y, hy, hgy⟩ := intermediate_value_Icc hxR hcont
        ⟨by have := le_abs_self (g x); linarith, h⟩
      refine ⟨y, lt_of_le_of_ne hy.1 ?_, hy.2, Or.inl hgy⟩
      rintro rfl; rw [hgy] at hx; linarith [le_abs_self lam]
  choose y hy using hleft
  choose y' hy' using hright
  let pt : Fin N × Bool → ℝ := fun p => if p.2 then y' p.1 else y p.1
  have hpt_in : ∀ p, L p.1 ≤ pt p ∧ pt p ≤ R p.1 := by
    rintro ⟨i, b⟩
    have := (hmid i).choose_spec
    cases b
    · exact ⟨(hy i).1, show y i ≤ R i by linarith [(hy i).2.1, this.2.1]⟩
    · exact ⟨show L i ≤ y' i by linarith [(hy' i).1, this.1], (hy' i).2.1⟩
  have hpt_lev : ∀ p, g (pt p) = lam ∨ g (pt p) = -lam := by
    rintro ⟨i, b⟩; cases b
    · exact (hy i).2.2
    · exact (hy' i).2.2
  have hinj : Function.Injective pt := by
    rintro ⟨i, b⟩ ⟨j, c⟩ h
    rcases lt_trichotomy i j with hij | rfl | hij
    · have := hsep i j hij
      have := hpt_in ⟨i, b⟩
      have := hpt_in ⟨j, c⟩
      simp only at *
      linarith
    · cases b <;> cases c
      · rfl
      · change y i = y' i at h; linarith [(hy i).2.1, (hy' i).1]
      · change y' i = y i at h; linarith [(hy i).2.1, (hy' i).1]
      · rfl
    · have := hsep j i hij
      have := hpt_in ⟨i, b⟩
      have := hpt_in ⟨j, c⟩
      simp only at *
      linarith
  set s := (Finset.univ : Finset (Fin N × Bool)).image pt
  have hcard : s.card = 2 * N := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool]
    ring
  have hbound : ∀ ℓ, (ℓ = lam ∨ ℓ = -lam) → (s.filter (fun x => g x = ℓ)).card ≤ D := by
    intro ℓ hℓ
    refine hroots _ ℓ hℓ fun x hx => ?_
    obtain ⟨hxs, hgx⟩ := Finset.mem_filter.1 hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hxs
    exact ⟨(hlo _).trans (hpt_in p).1, (hpt_in p).2.trans (hhi _), hgx⟩
  have hsub : s ⊆ s.filter (fun x => g x = lam) ∪ s.filter (fun x => g x = -lam) := by
    intro x hx
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.1 hx
    rcases hpt_lev p with h | h
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hx, h⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hx, h⟩)
  have := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  have := hbound lam (Or.inl rfl)
  have := hbound (-lam) (Or.inr rfl)
  omega

open Polynomial in
/-- **Level sets of cosine polynomials.** Let $g(\varphi) = \sum_{k \in S} a_k \cos k\varphi$
with a finite set $S \subseteq [0, m]$ of natural numbers, real $a_k$, $m \ge 1$, $m \in S$ and
$a_m \ne 0$. Then for every real $\ell$, every finite set of points $\varphi \in [0, \pi]$ with
$g(\varphi) = \ell$ has at most $2m$ elements. -/
theorem card_level_le (S : Finset ℕ) (a : ℕ → ℝ) {m : ℕ} (hm : 1 ≤ m) (hS : ∀ k ∈ S, k ≤ m)
    (hmS : m ∈ S) (ham : a m ≠ 0) (ℓ : ℝ) (s : Finset ℝ)
    (hs : ∀ φ ∈ s, 0 ≤ φ ∧ φ ≤ Real.pi ∧ ∑ k ∈ S, a k * Real.cos (k * φ) = ℓ) :
    s.card ≤ 2 * m := by
  classical
  set p : ℂ[X] := ∑ k ∈ S, C (a k : ℂ) * (X ^ (m + k) + X ^ (m - k)) - C (2 * ℓ : ℂ) * X ^ m
    with hp
  have hcoeff : ∀ N, p.coeff N = ∑ k ∈ S, (a k : ℂ) * ((if N = m + k then 1 else 0) +
      (if N = m - k then 1 else 0)) - 2 * ℓ * (if N = m then 1 else 0) := by
    intro N
    rw [hp, Polynomial.coeff_sub, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul,
      Polynomial.coeff_X_pow]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_add, Polynomial.coeff_X_pow,
      Polynomial.coeff_X_pow]
  have hdeg : p.natDegree ≤ 2 * m := by
    rw [Polynomial.natDegree_le_iff_coeff_eq_zero]
    intro N hN
    rw [hcoeff]
    have : ∀ k ∈ S, (a k : ℂ) * ((if N = m + k then 1 else 0) +
        (if N = m - k then 1 else 0)) = 0 := fun k hk => by
      have := hS k hk
      rw [ite_eq_right (by omega), ite_eq_right (by omega)]; simp
    rw [Finset.sum_eq_zero this, ite_eq_right (by omega)]
    simp
  have hp0 : p ≠ 0 := by
    intro h0
    have h := hcoeff (2 * m)
    rw [h0, Polynomial.coeff_zero, Finset.sum_eq_single m, ite_eq_left (by ring),
      ite_eq_right (by omega),
      ite_eq_right (by omega)] at h
    · apply ham
      exact_mod_cast (by simpa using h.symm : (a m : ℂ) = 0)
    · intro k hk hkm
      rw [ite_eq_right (by omega), ite_eq_right (by have := hS k hk; omega)]; simp
    · intro h; exact absurd hmS h
  -- the points map injectively to roots of `p`
  let u : ℝ → ℂ := fun φ => Complex.exp (φ * Complex.I)
  have hinj : Set.InjOn u s := by
    intro φ₁ h₁ φ₂ h₂ h
    have harg : ∀ φ ∈ s, Complex.arg (u φ) = φ := fun φ hφ => by
      obtain ⟨h0, hπ, -⟩ := hs φ hφ
      simp only [u]
      rw [Complex.exp_mul_I, Complex.arg_cos_add_sin_mul_I ⟨by linarith [Real.pi_pos], hπ⟩]
    rw [← harg φ₁ h₁, ← harg φ₂ h₂, h]
  have hroot : ∀ φ ∈ s, u φ ∈ p.roots.toFinset := fun φ hφ => by
    obtain ⟨-, -, hsum⟩ := hs φ hφ
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hp0, Polynomial.IsRoot.def]
    have hpow : ∀ j : ℕ, u φ ^ j = Complex.exp ((j * φ : ℝ) * Complex.I) := fun j => by
      simp only [u]; rw [← Complex.exp_nat_mul]; push_cast; ring_nf
    have hterm : ∀ k ∈ S, (a k : ℂ) * (u φ ^ (m + k) + u φ ^ (m - k)) =
        u φ ^ m * (2 * (a k * Real.cos (k * φ) : ℝ)) := fun k hk => by
      have hkm := hS k hk
      rw [hpow, hpow, hpow, Nat.cast_sub hkm]
      push_cast
      rw [Complex.cos, show ((m : ℂ) + k) * φ * Complex.I = m * φ * Complex.I + k * φ * Complex.I
        by ring, show ((m : ℂ) - k) * φ * Complex.I = m * φ * Complex.I + -(k * φ) * Complex.I by
        ring, Complex.exp_add, Complex.exp_add]
      ring_nf
    simp only [hp, Polynomial.eval_sub, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have : ∑ k ∈ S, (2 * (a k * Real.cos (k * φ) : ℝ) : ℂ) = 2 * ℓ := by
      rw [← hsum]; push_cast; rw [Finset.mul_sum]
    rw [this]
    ring
  calc s.card = (s.image u).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ p.roots.toFinset.card := Finset.card_le_card fun z hz => by
        obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.1 hz
        exact hroot φ hφ
    _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
    _ ≤ p.natDegree := Polynomial.card_roots' p
    _ ≤ 2 * m := hdeg

end MathlibExt.Analysis.FlatLittlewood
