/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Basic.Complex.Basic
public import MathlibExt.Algebra.LinearRecurrence
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.Ring

/-!
# The Addition-Multiplication Lemma for annihilators

We prove that annihilators of sequences are stable under linear combinations and termwise
products: the product of the annihilating polynomials annihilates any linear combination of
the sequences, and, for two nonzero complex polynomials annihilating two sequences, the
product of `X - r₁ r₂` over all pairs of their roots (listed with multiplicity) annihilates
the termwise product of the two sequences.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Lemma 3.8 (`fq-2024-hendel08232024rev2-lem-3.8`); part (ii) quoted from Jarden.
-/

namespace MetaMathlibExt

@[expose] public section

open Polynomial

private def shift (K : Type*) [Semiring K] : Module.End K (ℕ → K) :=
  LinearMap.funLeft K K (· + 1)

private theorem shift_apply {K : Type*} [Semiring K] (G : ℕ → K) (s : ℕ) :
    (shift K) G s = G (s + 1) :=
  rfl

private theorem shift_pow_apply {K : Type*} [Semiring K] (n : ℕ) (G : ℕ → K) (s : ℕ) :
    ((shift K) ^ n) G s = G (s + n) := by
  induction n generalizing s with
  | zero =>
    rw [pow_zero, one_apply_eq_self, add_zero]
  | succ n ih =>
    rw [pow_succ', mul_apply_eq_comp, shift_apply, ih]
    congr 1
    omega

private theorem aeval_shift_apply {K : Type*} [Field K] (p : K[X]) (G : ℕ → K) (s : ℕ) :
    (Polynomial.aeval (shift K) p) G s = p.sum (fun i a => a * G (s + i)) := by
  rw [Polynomial.aeval_endomorphism, Polynomial.sum_def, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [Pi.smul_apply, shift_pow_apply, smul_eq_mul]

private theorem annihilatesSeq_iff_aeval {K : Type*} [Field K] (p : K[X]) (G : ℕ → K) :
    AnnihilatesSeq p G ↔ Polynomial.aeval (shift K) p G = 0 := by
  constructor
  · intro h
    funext s
    rw [aeval_shift_apply]
    exact h s
  · intro h s
    have hs := congrFun h s
    rwa [aeval_shift_apply, Pi.zero_apply] at hs

private theorem part1 {K : Type*} [Field K] {ι : Type*} (I : Finset ι) (A : ι → K[X])
    (G : ι → ℕ → K) (c : ι → K) (h : ∀ i ∈ I, AnnihilatesSeq (A i) (G i)) :
    AnnihilatesSeq (∏ i ∈ I, A i) (fun s => ∑ i ∈ I, c i * G i s) := by
  classical
  rw [annihilatesSeq_iff_aeval]
  have hfun : (fun s => ∑ i ∈ I, c i * G i s) = ∑ i ∈ I, c i • G i := by
    funext s
    simp [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  rw [hfun, map_sum]
  apply Finset.sum_eq_zero
  intro i hi
  rw [map_smul]
  have hPi : (∏ j ∈ I, A j) = (∏ j ∈ I.erase i, A j) * A i :=
    (Finset.prod_erase_mul I A hi).symm
  rw [hPi, Polynomial.aeval_mul, mul_apply_eq_comp]
  have h0 : Polynomial.aeval (shift K) (A i) (G i) = 0 :=
    (annihilatesSeq_iff_aeval _ _).mp (h i hi)
  rw [h0, map_zero, smul_zero]

private theorem aeval_X_sub_C_apply {K : Type*} [Field K] (w : K) (T : ℕ → K) (s : ℕ) :
    (Polynomial.aeval (shift K) (X - C w)) T s = T (s + 1) - w * T s := by
  rw [map_sub, LinearMap.sub_apply, Pi.sub_apply, Polynomial.aeval_X, Polynomial.aeval_C,
    Module.algebraMap_end_apply, Pi.smul_apply, smul_eq_mul, shift_apply]

private theorem aeval_X_sub_C_prod (u v : ℂ) (H S : ℕ → ℂ) :
    (Polynomial.aeval (shift ℂ) (X - C (u * v))) (fun s => H s * S s)
      = (fun s => u * (H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s))
        + (fun s => (Polynomial.aeval (shift ℂ) (X - C u)) H s * S (s + 1)) := by
  funext s
  rw [Pi.add_apply]
  simp only [aeval_X_sub_C_apply]
  change H (s + 1) * S (s + 1) - (u * v) * (H s * S s) =
    u * (H s * (S (s + 1) - v * S s)) + (H (s + 1) - u * H s) * S (s + 1)
  ring

private theorem annihilatesSeq_shift {K : Type*} [Semiring K] (t : K[X]) (S : ℕ → K)
    (h : AnnihilatesSeq t S) : AnnihilatesSeq t (fun s => S (s + 1)) := by
  intro s
  have hidx : ∀ (i : ℕ), (fun s => S (s + 1)) (s + i) = S (s + 1 + i) := by
    intro i
    change S (s + i + 1) = S (s + 1 + i)
    congr 1
    omega
  simp only [hidx]
  exact h (s + 1)

private theorem eq_zero_of_roots_eq_zero {t : ℂ[X]} (ht0 : t ≠ 0) (hr : t.roots = 0)
    {H : ℕ → ℂ} (hH : AnnihilatesSeq t H) : H = 0 := by
  have htC : t = C (t.coeff 0) := IsAlgClosed.roots_eq_zero_iff.mp hr
  have hc0 : t.coeff 0 ≠ 0 := by
    intro hc
    apply ht0
    rw [htC, hc]
    exact map_zero _
  funext s
  have hs := hH s
  rw [htC] at hs
  have h0 : (fun i a => a * H (s + i)) 0 0 = 0 := zero_mul _
  rw [Polynomial.sum_C_index h0] at hs
  have hsbeta : t.coeff 0 * H (s + 0) = 0 := hs
  rw [add_zero] at hsbeta
  exact (mul_eq_zero.mp hsbeta).resolve_left hc0

private noncomputable def Qpoly (r₁ r₂ : Multiset ℂ) : ℂ[X] :=
  ((r₁ ×ˢ r₂).map (fun r => X - C (r.1 * r.2))).prod

private theorem Qpoly_add_left (a b c : Multiset ℂ) :
    Qpoly (a + b) c = Qpoly a c * Qpoly b c := by
  simp only [Qpoly, Multiset.add_product, Multiset.map_add, Multiset.prod_add]

private theorem Qpoly_add_right (a b c : Multiset ℂ) :
    Qpoly a (b + c) = Qpoly a b * Qpoly a c := by
  simp only [Qpoly, Multiset.product_add, Multiset.map_add, Multiset.prod_add]

private theorem Qpoly_single_single (u v : ℂ) :
    Qpoly {u} {v} = X - C (u * v) := by
  simp only [Qpoly, Multiset.product_singleton, Multiset.map_singleton,
    Multiset.prod_singleton]

private theorem key : ∀ (n : ℕ) (t₁ t₂ : ℂ[X]) (H S : ℕ → ℂ),
    t₁ ≠ 0 → t₂ ≠ 0 → t₁.roots.card + t₂.roots.card = n →
    AnnihilatesSeq t₁ H → AnnihilatesSeq t₂ S →
    AnnihilatesSeq (Qpoly t₁.roots t₂.roots) (fun s => H s * S s) := by
  intro n t₁ t₂ H S h₁ h₂ hcard hH hS
  induction n generalizing t₁ t₂ H S with
  | zero =>
    have hc1 : t₁.roots.card = 0 := by omega
    have hr1 : t₁.roots = 0 := Multiset.card_eq_zero.mp hc1
    have hH0 : H = 0 := eq_zero_of_roots_eq_zero h₁ hr1 hH
    have hHS : (fun s => H s * S s) = 0 := by
      funext s
      rw [hH0]
      change (0 : ℕ → ℂ) s * S s = (0 : ℕ → ℂ) s
      rw [Pi.zero_apply, zero_mul]
    rw [hHS]
    exact annihilatesSeq_zero _
  | succ n IH =>
    by_cases hr₁ : t₁.roots = 0
    · have hH0 : H = 0 := eq_zero_of_roots_eq_zero h₁ hr₁ hH
      have hHS : (fun s => H s * S s) = 0 := by
        funext s
        rw [hH0]
        change (0 : ℕ → ℂ) s * S s = (0 : ℕ → ℂ) s
        rw [Pi.zero_apply, zero_mul]
      rw [hHS]
      exact annihilatesSeq_zero _
    · by_cases hr₂ : t₂.roots = 0
      · have hS0 : S = 0 := eq_zero_of_roots_eq_zero h₂ hr₂ hS
        have hHS : (fun s => H s * S s) = 0 := by
          funext s
          rw [hS0]
          change H s * (0 : ℕ → ℂ) s = (0 : ℕ → ℂ) s
          rw [Pi.zero_apply, mul_zero]
        rw [hHS]
        exact annihilatesSeq_zero _
      · obtain ⟨u, hu⟩ := Multiset.exists_mem_of_ne_zero hr₁
        obtain ⟨v, hv⟩ := Multiset.exists_mem_of_ne_zero hr₂
        have hroot1 : t₁.IsRoot u := (Polynomial.mem_roots h₁).mp hu
        have hroot2 : t₂.IsRoot v := (Polynomial.mem_roots h₂).mp hv
        obtain ⟨t₁', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot1
        obtain ⟨t₂', rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hroot2
        have ht1' : t₁' ≠ 0 := right_ne_zero_of_mul h₁
        have ht2' : t₂' ≠ 0 := right_ne_zero_of_mul h₂
        have hroots1 : ((X - C u : ℂ[X]) * t₁').roots = {u} + t₁'.roots := by
          rw [Polynomial.roots_mul h₁, Polynomial.roots_X_sub_C]
        have hroots2 : ((X - C v : ℂ[X]) * t₂').roots = {v} + t₂'.roots := by
          rw [Polynomial.roots_mul h₂, Polynomial.roots_X_sub_C]
        have hH' : AnnihilatesSeq t₁'
            ((Polynomial.aeval (shift ℂ) (X - C u)) H) := by
          have hbase : (Polynomial.aeval (shift ℂ) ((X - C u : ℂ[X]) * t₁')) H = 0 :=
            (annihilatesSeq_iff_aeval _ _).mp hH
          have hH0 : (Polynomial.aeval (shift ℂ) (t₁' * (X - C u))) H = 0 := by
            rw [mul_comm t₁' (X - C u)]
            exact hbase
          have hH0' : (Polynomial.aeval (shift ℂ) t₁')
              ((Polynomial.aeval (shift ℂ) (X - C u)) H) = 0 := by
            rw [← mul_apply_eq_comp, ← Polynomial.aeval_mul]
            exact hH0
          exact (annihilatesSeq_iff_aeval _ _).mpr hH0'
        have hS' : AnnihilatesSeq t₂'
            ((Polynomial.aeval (shift ℂ) (X - C v)) S) := by
          have hbase : (Polynomial.aeval (shift ℂ) ((X - C v : ℂ[X]) * t₂')) S = 0 :=
            (annihilatesSeq_iff_aeval _ _).mp hS
          have hS0 : (Polynomial.aeval (shift ℂ) (t₂' * (X - C v))) S = 0 := by
            rw [mul_comm t₂' (X - C v)]
            exact hbase
          have hS0' : (Polynomial.aeval (shift ℂ) t₂')
              ((Polynomial.aeval (shift ℂ) (X - C v)) S) = 0 := by
            rw [← mul_apply_eq_comp, ← Polynomial.aeval_mul]
            exact hS0
          exact (annihilatesSeq_iff_aeval _ _).mpr hS0'
        have e1 : ((X - C u : ℂ[X]) * t₁').roots.card = t₁'.roots.card + 1 := by
          rw [hroots1, Multiset.card_add, Multiset.card_singleton]
          omega
        have e2 : ((X - C v : ℂ[X]) * t₂').roots.card = t₂'.roots.card + 1 := by
          rw [hroots2, Multiset.card_add, Multiset.card_singleton]
          omega
        have hsum : t₁'.roots.card + 1 + (t₂'.roots.card + 1) = n + 1 := by
          rw [← e1, ← e2]
          exact hcard
        have c1 : t₁'.roots.card + ((X - C v : ℂ[X]) * t₂').roots.card = n := by omega
        have c2 : ((X - C u : ℂ[X]) * t₁').roots.card + t₂'.roots.card = n := by omega
        have hshift : AnnihilatesSeq ((X - C v : ℂ[X]) * t₂') (fun s => S (s + 1)) :=
          annihilatesSeq_shift _ _ hS
        have IH1 : AnnihilatesSeq
            (Qpoly {u} t₂'.roots * Qpoly t₁'.roots t₂'.roots)
            (fun s => H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s) := by
          have h := IH _ _ _ _ h₁ ht2' c2 hH hS'
          rwa [hroots1, Qpoly_add_left] at h
        have IH2 : AnnihilatesSeq
            (Qpoly t₁'.roots {v} * Qpoly t₁'.roots t₂'.roots)
            (fun s => (Polynomial.aeval (shift ℂ) (X - C u)) H s * S (s + 1)) := by
          have h := IH _ _ _ _ ht1' h₂ c1 hH' hshift
          rwa [hroots2, Qpoly_add_right] at h
        have hQ : Qpoly (((X - C u : ℂ[X]) * t₁').roots)
              (((X - C v : ℂ[X]) * t₂').roots)
            = (X - C (u * v)) * (Qpoly {u} t₂'.roots * Qpoly t₁'.roots {v} *
              Qpoly t₁'.roots t₂'.roots) := by
          rw [hroots1, hroots2, Qpoly_add_left, Qpoly_add_right, Qpoly_add_right,
            Qpoly_single_single]
          ring
        rw [hQ, annihilatesSeq_iff_aeval, mul_comm (X - C (u * v)), Polynomial.aeval_mul,
          mul_apply_eq_comp, aeval_X_sub_C_prod, map_add]
        have e1' : (Polynomial.aeval (shift ℂ)
              (Qpoly {u} t₂'.roots * Qpoly t₁'.roots {v} *
                Qpoly t₁'.roots t₂'.roots))
              (fun s => u * (H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s)) = 0 := by
          have hsm : (fun s => u * (H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s))
              = u • (fun s => H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s) := by
            funext s
            rw [Pi.smul_apply, smul_eq_mul]
          rw [hsm]
          have hR : Qpoly {u} t₂'.roots * Qpoly t₁'.roots {v} *
                Qpoly t₁'.roots t₂'.roots
              = Qpoly t₁'.roots {v} *
                (Qpoly {u} t₂'.roots * Qpoly t₁'.roots t₂'.roots) := by ring
          rw [hR, Polynomial.aeval_mul, mul_apply_eq_comp]
          have hIH1 : (Polynomial.aeval (shift ℂ)
              (Qpoly {u} t₂'.roots * Qpoly t₁'.roots t₂'.roots))
              (fun s => H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s) = 0 :=
            (annihilatesSeq_iff_aeval _ _).mp IH1
          have h0 : (Polynomial.aeval (shift ℂ)
              (Qpoly {u} t₂'.roots * Qpoly t₁'.roots t₂'.roots))
              (u • (fun s => H s * (Polynomial.aeval (shift ℂ) (X - C v)) S s)) = 0 := by
            rw [map_smul, hIH1, smul_zero]
          rw [h0, map_zero]
        have e2' : (Polynomial.aeval (shift ℂ)
              (Qpoly {u} t₂'.roots * Qpoly t₁'.roots {v} *
                Qpoly t₁'.roots t₂'.roots))
              (fun s => (Polynomial.aeval (shift ℂ) (X - C u)) H s * S (s + 1)) = 0 := by
          have hR' : Qpoly {u} t₂'.roots * Qpoly t₁'.roots {v} *
                Qpoly t₁'.roots t₂'.roots
              = Qpoly {u} t₂'.roots *
                (Qpoly t₁'.roots {v} * Qpoly t₁'.roots t₂'.roots) := by ring
          rw [hR', Polynomial.aeval_mul, mul_apply_eq_comp]
          have hIH2 : (Polynomial.aeval (shift ℂ)
              (Qpoly t₁'.roots {v} * Qpoly t₁'.roots t₂'.roots))
              (fun s => (Polynomial.aeval (shift ℂ) (X - C u)) H s * S (s + 1)) = 0 :=
            (annihilatesSeq_iff_aeval _ _).mp IH2
          rw [hIH2, map_zero]
        rw [e1', e2', add_zero]

private theorem part2 (p₁ p₂ : ℂ[X]) (G₁ G₂ : ℕ → ℂ) (hp₁ : p₁ ≠ 0) (hp₂ : p₂ ≠ 0)
    (hG₁ : AnnihilatesSeq p₁ G₁) (hG₂ : AnnihilatesSeq p₂ G₂) :
    AnnihilatesSeq ((p₁.roots ×ˢ p₂.roots).map (fun r => X - C (r.1 * r.2))).prod
      (fun s => G₁ s * G₂ s) :=
  key _ p₁ p₂ G₁ G₂ hp₁ hp₂ rfl hG₁ hG₂

/-- **The Addition-Multiplication Lemma for annihilators.** Let $E$ be the translation operator
$E(G_s) = G_{s+1}$ on sequences. (i) Let $K$ be a field, $I$ a finite index set, and for each
$i \in I$ let $A_i \in K[X]$, $G_i \colon \mathbb{N} \to K$ and $c_i \in K$. If $A_i(E)$
annihilates $G_i$ for every $i \in I$, then $\prod_{i \in I} A_i(E)$ annihilates the sequence
$s \mapsto \sum_{i \in I} c_i G_i(s)$. (ii) Let $p_1, p_2 \in \mathbb{C}[X]$ be nonzero
polynomials and $G_1, G_2 \colon \mathbb{N} \to \mathbb{C}$ sequences such that $p_1(E)$
annihilates $G_1$ and $p_2(E)$ annihilates $G_2$. If $r_{1,1}, \dots, r_{1,m}$ and
$r_{2,1}, \dots, r_{2,n}$ are the complex roots of $p_1$ and $p_2$, listed with multiplicity,
then $\prod_{j=1}^{m} \prod_{j'=1}^{n} (E - r_{1,j} r_{2,j'})$ annihilates the termwise product
$s \mapsto G_1(s) G_2(s)$.

Source: Emily J. Evans and Russell Jay Hendel, *Recursions and Characteristic Polynomials of the
Rows of the Circuit Array*, Fibonacci Quarterly 62 (2024), Article 62-4/hendel08232024rev2,
Lemma 3.8 (`fq-2024-hendel08232024rev2-lem-3.8`); part (ii) quoted from Jarden. -/
public theorem annihilatesSeq_sum_prod_and_mul :
    (∀ {K : Type*} [Field K] {ι : Type*} (I : Finset ι) (A : ι → K[X]) (G : ι → ℕ → K)
        (c : ι → K), (∀ i ∈ I, AnnihilatesSeq (A i) (G i)) →
        AnnihilatesSeq (∏ i ∈ I, A i) (fun s => ∑ i ∈ I, c i * G i s)) ∧
      ∀ (p₁ p₂ : ℂ[X]) (G₁ G₂ : ℕ → ℂ), p₁ ≠ 0 → p₂ ≠ 0 →
        AnnihilatesSeq p₁ G₁ → AnnihilatesSeq p₂ G₂ →
        AnnihilatesSeq ((p₁.roots ×ˢ p₂.roots).map (fun r => X - C (r.1 * r.2))).prod
          (fun s => G₁ s * G₂ s) :=
  ⟨fun I A G c h => part1 I A G c h,
    fun p₁ p₂ G₁ G₂ hp₁ hp₂ hG₁ hG₂ => part2 p₁ p₂ G₁ G₂ hp₁ hp₂ hG₁ hG₂⟩

end

end MetaMathlibExt
