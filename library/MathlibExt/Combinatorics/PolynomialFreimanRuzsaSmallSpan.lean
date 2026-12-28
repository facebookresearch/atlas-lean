/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Module.ZMod
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.LinearAlgebra.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import MathlibExt.Combinatorics.ConjectureOfMarton

/-!
# Large subsets with small span in sets of small doubling over the two-element field

The polynomial Freiman–Ruzsa conjecture over `𝔽₂` holds: for some polynomials `P` and `Q`, every
nonempty finite set `A ⊆ 𝔽₂ⁿ` with `|A + A| ≤ K |A|` has a subset `A'` with `|A| ≤ P(K) |A'|` and
`|span A'| ≤ Q(K) |A'|`. The proof takes `P = 2 X ^ 12` and `Q = 4 X ^ 12`.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted

/-! Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`OWR-12177-008`, dataset id 30002239), CC BY 4.0. Source: Complexity Theory (2013), Oberwolfach
Reports, DOI 10.4171/owr/2012/54, pp. 3267--3304. -/

/-- **Polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2$.** There are real polynomials $P$
and $Q$, with $P(K) > 0$ and $Q(K) > 0$ for every real $K \ge 1$, such that for every
$n \in \mathbb{N}$, every nonempty finite set $A \subseteq \mathbb{F}_2^n$ and every real $K \ge 1$
with $|A + A| \le K|A|$, there is a subset $A' \subseteq A$ with $|A| / P(K) \le |A'|$ and
$|\operatorname{span}(A')| \le Q(K)\,|A'|$, where $\operatorname{span}(A')$ is the
$\mathbb{F}_2$-linear span of $A'$.

The problem is recorded as OWR-12177-008. It was proved by Gowers, Green, Manners and Tao
(arXiv:2311.05762). -/
def conjecture : Prop :=
  ∃ P Q : Polynomial ℝ,
    (∀ K : ℝ, 1 ≤ K → 0 < P.eval K ∧ 0 < Q.eval K) ∧
    ∀ (n : ℕ) (A : Finset (Fin n → ZMod 2)) (K : ℝ),
      1 ≤ K →
      A.Nonempty →
      ((((A.product A).image (fun p => p.1 + p.2)).card : ℝ)) ≤ K * (A.card : ℝ) →
      ∃ A' : Finset (Fin n → ZMod 2), A' ⊆ A ∧
        (A.card : ℝ) / P.eval K ≤ (A'.card : ℝ) ∧
        (Nat.card ↥(Submodule.span (ZMod 2) (↑A' : Set (Fin n → ZMod 2))) : ℝ) ≤
          Q.eval K * (A'.card : ℝ)

/-- In a finite vector space over `𝔽₂`, a nonempty set `A` covered by at most `T` cosets of a
subgroup `H` has a subset with at least `|A| / T` elements whose span has at most `2 |H|`
elements. -/
private theorem exists_subset_card_span_le {G : Type*} [AddCommGroup G] [Module (ZMod 2) G]
    [Finite G] {A : Finset G} (hA : A.Nonempty) {H : AddSubgroup G} {T : ℝ}
    (h : CovByVAdd G T (A : Set G) (H : Set G)) :
    ∃ A' ⊆ A, (A.card : ℝ) / T ≤ A'.card ∧
      Nat.card (Submodule.span (ZMod 2) (A' : Set G)) ≤ 2 * Nat.card H := by
  classical
  obtain ⟨F, hF, hAF⟩ := h
  have hcov : ∀ a ∈ A, ∃ f ∈ F, a - f ∈ H := fun a ha ↦ by
    obtain ⟨f, hf, x, hx, rfl⟩ := hAF ha
    exact ⟨f, hf, by simpa using hx⟩
  choose! g hgF hgH using hcov
  have hF0 : F.Nonempty := hA.elim fun a ha ↦ ⟨g a, hgF a ha⟩
  have hT : 0 < T := (Nat.cast_pos.2 hF0.card_pos).trans_le hF
  -- Some coset contains at least the average number of elements of `A`.
  obtain ⟨f, -, hf⟩ := Finset.exists_le_card_fiber_of_nsmul_le_card_of_maps_to hgF hF0
    (b := (A.card : ℝ) / T) (by
      rw [nsmul_eq_mul, mul_div_assoc', div_le_iff₀ hT, mul_comm]
      gcongr)
  refine ⟨{a ∈ A | g a = f}, Finset.filter_subset _ _, hf, ?_⟩
  -- These elements lie in the image of `(c, x) ↦ c • f + x` on `𝔽₂ × H`.
  let φ := (LinearMap.toSpanSingleton (ZMod 2) G f).coprod (AddSubgroup.toZModSubmodule 2 H).subtype
  have hspan : Submodule.span (ZMod 2) (({a ∈ A | g a = f} : Finset G) : Set G) ≤
      LinearMap.range φ := by
    refine Submodule.span_le.2 fun a ha ↦ ?_
    obtain ⟨haA, rfl⟩ := Finset.mem_filter.1 ha
    exact ⟨(1, ⟨a - g a, hgH a haA⟩), by simp [φ]⟩
  calc _ ≤ Nat.card (LinearMap.range φ) := Nat.card_mono (Set.toFinite _) hspan
    _ ≤ Nat.card (ZMod 2 × AddSubgroup.toZModSubmodule 2 H) := Finite.card_range_le φ
    _ = 2 * Nat.card H := by rw [Nat.card_prod, Nat.card_zmod]; rfl

/--
**Gowers–Green–Manners–Tao theorem (polynomial Freiman–Ruzsa over $\mathbb{F}_2$).** The
polynomial Freiman–Ruzsa conjecture over $\mathbb{F}_2$ holds: there are real polynomials $P$ and
$Q$, with $P(K) > 0$ and $Q(K) > 0$ for every real $K \ge 1$, such that for every
$n \in \mathbb{N}$, every nonempty finite set $A \subseteq \mathbb{F}_2^n$ and every real $K \ge 1$
with $|A + A| \le K|A|$, there is a subset $A' \subseteq A$ with $|A| / P(K) \le |A'|$ and
$|\operatorname{span}(A')| \le Q(K)\,|A'|$, where $\operatorname{span}(A')$ is the
$\mathbb{F}_2$-linear span of $A'$.

Gowers, Green, Manners and Tao prove that such a set $A$ is covered by polynomially many (in $K$)
cosets of a subspace of size at most $|A|$; the densest of these cosets gives the subset $A'$.

Source: W. T. Gowers, B. Green, F. Manners, T. Tao, On a conjecture of
Marton, arXiv:2311.05762 (November 2023), https://arxiv.org/abs/2311.05762. Moved from
`OpenConjectures/Combinatorics/PolynomialFreimanRuzsaBinary`.
-/
public theorem conjecture_holds : conjecture := by
  refine ⟨2 * Polynomial.X ^ 12, 4 * Polynomial.X ^ 12, ?_⟩
  simp only [Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_pow, Polynomial.eval_X]
  refine ⟨fun K hK ↦ ⟨by positivity, by positivity⟩, fun n A K hK hA h ↦ ?_⟩
  obtain ⟨H, hH, hcov⟩ := ConjectureOfMartonWanted.ConjectureOfMarton.theorem_1_2 n A K hA (by
    rw [← Finset.coe_add, Set.ncard_coe_finset, Set.ncard_coe_finset]
    exact h)
  rw [Set.ncard_coe_finset] at hH
  obtain ⟨A', hA', hdense, hspan⟩ := exists_subset_card_span_le hA hcov
  refine ⟨A', hA', hdense, ?_⟩
  rw [div_le_iff₀' (by positivity)] at hdense
  have hspan' : (Nat.card (Submodule.span (ZMod 2) (A' : Set (Fin n → ZMod 2))) : ℝ) ≤
      2 * A.card := by exact_mod_cast hspan.trans (Nat.mul_le_mul_left 2 hH)
  linarith

end MathlibExt.Combinatorics.PolynomialFreimanRuzsaBinaryWanted
