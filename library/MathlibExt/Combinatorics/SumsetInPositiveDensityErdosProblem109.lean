/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import MathlibExt.Data.Set.Density
import Mathlib.Algebra.Order.Group.Indicator
import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# The Erdős sumset conjecture (Erdős Problem 109)

Every set `A ⊆ ℕ` of positive upper density contains a sumset `B + C` of two infinite sets
`B, C ⊆ ℕ`.

## Main definitions and results

Both declarations are in the namespace
`MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted`.

* `sumsetInPositiveUpperDensity`: the statement of the conjecture.
* `sumsetInPositiveUpperDensity_holds`: the conjecture holds.

## Proof outline

The proof given here is not the one of the source; it uses means on bounded functions on the
integers.

1. The shift-invariant means form a compact convex set, and one of them is positive on the
   indicator `f` of `A`, by averaging along initial segments on which `A` has large density. So some
   extreme point `L` of this set is positive on `f`. Extremality makes `L` ergodic: for `u` with
   values in `[0, 1]` and `w` bounded, the averages of `L (u (· + k) * w)` over `k < N` tend to
   `L u * L w` along every nonprincipal ultrafilter. Hence, for every `ε > 0`, some finite average
   of translates of `u` has second moment at most `L u ^ 2 + ε`.
2. For a function `G` of two integers that depends only on finitely many classes of each, let `D G`
   be the iterated mean of `f (m + n) * (G (m, n) - G (n, m))`. If `(D G) ^ 2` is at most `K` times
   the iterated mean of `G ^ 2` for all such `G`, then replacing a product `u (m) * w (n)` by the
   antisymmetrized average of `u (m + k) * w (n - k)` over the translations `k` of step 1 gives the
   same bound with `K / 2`. Iterating, `D G = 0`: the form with kernel `f (m + n)` is symmetric.
3. By this symmetry and a union bound, there are pairs `(m, n)` such that for every `k` below any
   given level there is a `c` with `k < |c|` for which `A` looks the same around `c` and around `m`
   in the window of radius `k` and `c + n ∈ A`, and likewise with `m` and `n` exchanged; here
   `c` ranges over a finite set depending only on `k`. A limit of such pairs along an ultrafilter
   gives two sets of integers from which the elements of `B` and `C` are chosen alternately. A
   translation then moves them into the natural numbers.

## References

* J. Moreira, F. K. Richter and D. Robertson, "A proof of a sumset conjecture of Erdős",
  Ann. of Math. (2) 189(2) (2019), 605–652, https://doi.org/10.4007/annals.2019.189.2.4,
  Theorem 1.2 (numbering of arXiv:1803.00498v6).
* Erdős Problem 109 in the community Erdős problem database, teorth/erdosproblems,
  `data/problems.yaml` lines 1978–1995 at commit 3c68f89625581208d3f2b47d754403d5893ee74b,
  https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L1978-L1995.

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`EP-109`), CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted

open Pointwise

/-- **Erdős Problem 109 (the Erdős sumset conjecture).** The upper density of a set
$A \subseteq \mathbb{N}$ is $\limsup_{N \to \infty} \lvert A \cap \{0, \dots, N - 1\} \rvert / N$.
This is the statement that every set $A \subseteq \mathbb{N}$ of positive upper density contains
$B + C = \{b + c \mid b \in B, c \in C\}$ for some infinite sets $B, C \subseteq \mathbb{N}$. -/
def sumsetInPositiveUpperDensity : Prop :=
  ∀ A : Set ℕ, 0 < A.upperDensity → ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A

open Filter Topology

/-- A real function is bounded. -/
private def Bdd {ι : Type*} (u : ι → ℝ) : Prop := ∃ C, ∀ i, |u i| ≤ C

private lemma bdd_const {ι : Type*} (c : ℝ) : Bdd (fun _ : ι => c) := ⟨|c|, fun _ => le_rfl⟩

private lemma bdd_of_mem {ι : Type*} {u : ι → ℝ} (h0 : ∀ i, 0 ≤ u i) (h1 : ∀ i, u i ≤ 1) :
    Bdd u := ⟨1, fun i => abs_le.2 ⟨by linarith [h0 i], h1 i⟩⟩

private lemma Bdd.add {ι : Type*} {u v : ι → ℝ} (hu : Bdd u) (hv : Bdd v) :
    Bdd fun i => u i + v i := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨E, hE⟩ := hv
  exact ⟨C + E, fun i => (abs_add_le _ _).trans (add_le_add (hC i) (hE i))⟩

private lemma Bdd.mul {ι : Type*} {u v : ι → ℝ} (hu : Bdd u) (hv : Bdd v) :
    Bdd fun i => u i * v i := by
  obtain ⟨C, hC⟩ := hu
  obtain ⟨E, hE⟩ := hv
  refine ⟨C * E, fun i => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (hC i) (hE i) (abs_nonneg _) ((abs_nonneg _).trans (hC i))

private lemma Bdd.smul {ι : Type*} {u : ι → ℝ} (c : ℝ) (hu : Bdd u) : Bdd fun i => c * u i :=
  (bdd_const c).mul hu

private lemma Bdd.sub {ι : Type*} {u v : ι → ℝ} (hu : Bdd u) (hv : Bdd v) :
    Bdd fun i => u i - v i := by
  simpa [sub_eq_add_neg] using hu.add (hv.smul (-1))

private lemma Bdd.sq {ι : Type*} {u : ι → ℝ} (hu : Bdd u) : Bdd fun i => u i ^ 2 := by
  simpa [pow_two] using hu.mul hu

private lemma Bdd.comp {ι κ : Type*} {u : ι → ℝ} (hu : Bdd u) (σ : κ → ι) :
    Bdd fun k => u (σ k) := by
  obtain ⟨C, hC⟩ := hu
  exact ⟨C, fun k => hC (σ k)⟩

private lemma Bdd.sum {ι κ : Type*} {u : κ → ι → ℝ} (s : Finset κ) (hu : ∀ k, Bdd (u k)) :
    Bdd fun i => ∑ k ∈ s, u k i := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using bdd_const (ι := ι) 0
  | insert a s ha ih => simpa only [Finset.sum_insert ha] using (hu a).add ih

private lemma bdd_of_finite {ι γ : Type*} [Finite γ] (g : γ → ℝ) (ψ : ι → γ) :
    Bdd fun i => g (ψ i) := by
  cases nonempty_fintype γ
  exact ⟨∑ c, |g c|, fun i => Finset.single_le_sum (f := fun c => |g c|)
    (fun _ _ => abs_nonneg _) (Finset.mem_univ (ψ i))⟩

/-- A functional on real functions that is linear and positive on the bounded ones. -/
private structure IsPos {ι : Type*} (L : (ι → ℝ) → ℝ) : Prop where
  add : ∀ {u v : ι → ℝ}, Bdd u → Bdd v → L (fun i => u i + v i) = L u + L v
  smul : ∀ (c : ℝ) {u : ι → ℝ}, Bdd u → L (fun i => c * u i) = c * L u
  nonneg : ∀ {u : ι → ℝ}, Bdd u → (∀ i, 0 ≤ u i) → 0 ≤ L u

namespace IsPos

private lemma zero {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) : L (fun _ => 0) = 0 := by
  simpa using hL.smul 0 (bdd_const 0)

private lemma const {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) (c : ℝ) :
    L (fun _ => c) = c * L (fun _ => 1) := by
  simpa using hL.smul c (bdd_const 1)

private lemma sub {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) {u v : ι → ℝ} (hu : Bdd u)
    (hv : Bdd v) : L (fun i => u i - v i) = L u - L v := by
  have h := hL.add hu (hv.smul (-1))
  rw [hL.smul _ hv] at h
  simpa [sub_eq_add_neg] using h

private lemma mono {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) {u v : ι → ℝ} (hu : Bdd u)
    (hv : Bdd v) (h : ∀ i, u i ≤ v i) : L u ≤ L v := by
  have h' := hL.nonneg (hv.sub hu) fun i => sub_nonneg.2 (h i)
  rw [hL.sub hv hu] at h'
  linarith

private lemma abs_le {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) {u : ι → ℝ} {C : ℝ}
    (h : ∀ i, |u i| ≤ C) : |L u| ≤ C * L (fun _ => 1) := by
  have hu : Bdd u := ⟨C, h⟩
  rw [_root_.abs_le]
  constructor
  · have := hL.mono (bdd_const (-C)) hu fun i => (_root_.abs_le.1 (h i)).1
    rw [hL.const] at this
    linarith
  · have := hL.mono hu (bdd_const C) fun i => (_root_.abs_le.1 (h i)).2
    rwa [hL.const] at this

private lemma sum {ι κ : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) {u : κ → ι → ℝ}
    (s : Finset κ) (hu : ∀ k, Bdd (u k)) : L (fun i => ∑ k ∈ s, u k i) = ∑ k ∈ s, L (u k) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hL.zero
  | insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    rw [hL.add (hu a) (Bdd.sum s hu), ih]

private lemma sq_le {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) (h1 : L (fun _ => 1) = 1)
    {u : ι → ℝ} (hu : Bdd u) : L u ^ 2 ≤ L (fun i => u i ^ 2) := by
  have h := hL.nonneg (hu.sub (bdd_const (L u))).sq fun i => sq_nonneg _
  have e : (fun i => (u i - L u) ^ 2) = fun i => u i ^ 2 - (2 * L u * u i - L u ^ 2) := by
    funext i
    ring
  rw [e, hL.sub hu.sq ((hu.smul _).sub (bdd_const _)), hL.sub (hu.smul _) (bdd_const _),
    hL.smul _ hu, hL.const, h1] at h
  linarith

private lemma mulLeft {ι : Type*} {L : (ι → ℝ) → ℝ} (hL : IsPos L) {v : ι → ℝ} (hv : Bdd v)
    (h0 : ∀ i, 0 ≤ v i) : IsPos fun w => L fun i => v i * w i where
  add {u w} hu hw := by
    simp only [mul_add]
    exact hL.add (hv.mul hu) (hv.mul hw)
  smul c u hu := by
    simp only [mul_left_comm _ c]
    exact hL.smul c (hv.mul hu)
  nonneg hu h := hL.nonneg (hv.mul hu) fun i => mul_nonneg (h0 i) (h i)

private lemma avg {ι : Type*} {P : ℕ → (ι → ℝ) → ℝ} (hP : ∀ k, IsPos (P k)) (N : ℕ) :
    IsPos fun w => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, P k w where
  add {u w} hu hw := by
    simp only [(hP _).add hu hw, Finset.sum_add_distrib, mul_add]
  smul c u hu := by
    simp only [(hP _).smul c hu, ← Finset.mul_sum]
    ring
  nonneg hu h := mul_nonneg (by positivity) (Finset.sum_nonneg fun k _ => (hP k).nonneg hu h)

end IsPos

private lemma avg_le {a : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (h : ∀ k, a k ≤ c) (N : ℕ) :
    (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, a k ≤ c := by
  have h1 : ∑ k ∈ Finset.range N, a k ≤ N * c := by
    simpa using Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => h k
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simpa using hc
  · have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [inv_mul_le_iff₀ hN']
    exact h1

/-- Pointwise limits along an ultrafilter of positive functionals of mass at most one. -/
private lemma exists_limit {ι : Type*} (U : Ultrafilter ℕ) (M : ℕ → (ι → ℝ) → ℝ)
    (hM : ∀ N, IsPos (M N)) (h1 : ∀ N, M N (fun _ => 1) ≤ 1) :
    ∃ L : (ι → ℝ) → ℝ, IsPos L ∧ (∀ u, Bdd u → Tendsto (fun N => M N u) U (𝓝 (L u))) ∧
      ∀ u, ¬ Bdd u → L u = 0 := by
  classical
  have key : ∀ u : ι → ℝ, Bdd u → ∃ l, Tendsto (fun N => M N u) U (𝓝 l) := by
    rintro u ⟨C, hC⟩
    have hb : ∀ N, M N u ∈ Set.Icc (-|C|) |C| := by
      intro N
      have h := (hM N).abs_le (C := |C|) fun i => (hC i).trans (le_abs_self C)
      exact abs_le.1 (h.trans (mul_le_of_le_one_right (abs_nonneg C) (h1 N)))
    obtain ⟨l, -, hl⟩ := (isCompact_Icc (a := -|C|) (b := |C|)).ultrafilter_le_nhds
      (U.map fun N => M N u) (by
        rw [le_principal_iff]
        exact (Filter.Eventually.of_forall hb :
          ∀ᶠ N in (U : Filter ℕ), M N u ∈ Set.Icc (-|C|) |C|))
    exact ⟨l, hl⟩
  choose! l hl using key
  have hL : ∀ u, Bdd u → Tendsto (fun N => M N u) U (𝓝 (if Bdd u then l u else 0)) := by
    intro u hu
    simpa [hu] using hl u hu
  refine ⟨fun u => if Bdd u then l u else 0, ⟨?_, ?_, ?_⟩, hL, fun u hu => by simp [hu]⟩
  · intro u v hu hv
    refine tendsto_nhds_unique (hL _ (hu.add hv)) ?_
    simpa only [(hM _).add hu hv] using (hL u hu).add (hL v hv)
  · intro c u hu
    refine tendsto_nhds_unique (hL _ (hu.smul c)) ?_
    simpa only [(hM _).smul c hu] using (hL u hu).const_mul c
  · intro u hu h
    exact ge_of_tendsto (hL u hu) (Filter.Eventually.of_forall fun N => (hM N).nonneg hu h)

/-- The shift-invariant means on bounded functions on the integers, extended by zero. -/
private def invMeans : Set ((ℤ → ℝ) → ℝ) :=
  {L | IsPos L ∧ L (fun _ => 1) = 1 ∧ (∀ u : ℤ → ℝ, L (fun n => u (n + 1)) = L u) ∧
    ∀ u, ¬ Bdd u → L u = 0}

private lemma isCompact_invMeans : IsCompact invMeans := by
  have hbd : ∀ u : ℤ → ℝ, ∃ C : ℝ, 0 ≤ C ∧ (Bdd u → ∀ i, |u i| ≤ C) := by
    intro u
    by_cases hu : Bdd u
    · obtain ⟨C, hC⟩ := hu
      exact ⟨C, (abs_nonneg _).trans (hC 0), fun _ => hC⟩
    · exact ⟨0, le_rfl, fun h => absurd h hu⟩
  choose C hC0 hC using hbd
  refine (isCompact_univ_pi fun u => isCompact_Icc (a := -C u) (b := C u)).of_isClosed_subset
    ?_ ?_
  · have e : invMeans = {L : (ℤ → ℝ) → ℝ |
        (∀ u v : ℤ → ℝ, Bdd u → Bdd v → L (fun i => u i + v i) = L u + L v) ∧
        (∀ (c : ℝ) (u : ℤ → ℝ), Bdd u → L (fun i => c * u i) = c * L u) ∧
        (∀ u : ℤ → ℝ, Bdd u → (∀ i, 0 ≤ u i) → 0 ≤ L u) ∧
        L (fun _ => 1) = 1 ∧ (∀ u : ℤ → ℝ, L (fun n => u (n + 1)) = L u) ∧
        ∀ u, ¬ Bdd u → L u = 0} := by
      ext L
      constructor
      · rintro ⟨h, h'⟩
        exact ⟨fun u v => h.add, fun c u => h.smul c, fun u => h.nonneg, h'⟩
      · rintro ⟨h1, h2, h3, h'⟩
        exact ⟨⟨h1 _ _, fun c => h2 c _, h3 _⟩, h'⟩
    rw [e]
    simp only [Set.ofPred_and, Set.ofPred_forall]
    refine IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_ (IsClosed.inter ?_
      (IsClosed.inter ?_ ?_))))
    · exact isClosed_iInter fun u => isClosed_iInter fun v => isClosed_iInter fun _ =>
        isClosed_iInter fun _ => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun c => isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun u => isClosed_iInter fun _ => isClosed_iInter fun _ =>
        isClosed_le (by fun_prop) (by fun_prop)
    · exact isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun u => isClosed_eq (by fun_prop) (by fun_prop)
    · exact isClosed_iInter fun u => isClosed_iInter fun _ =>
        isClosed_eq (by fun_prop) (by fun_prop)
  · rintro L ⟨hL, h1, -, h0⟩ u -
    by_cases hu : Bdd u
    · have := hL.abs_le (hC u hu)
      rw [h1, mul_one] at this
      exact abs_le.1 this
    · rw [h0 u hu]
      exact ⟨neg_nonpos.2 (hC0 u), hC0 u⟩

/-- Some extreme invariant mean is positive on `a` as soon as some invariant mean is. -/
private lemma exists_extreme {a : ℤ → ℝ} {L₀ : (ℤ → ℝ) → ℝ} (hL₀ : L₀ ∈ invMeans)
    (h₀ : 0 < L₀ a) : ∃ L ∈ invMeans.extremePoints ℝ, 0 < L a := by
  have hcont : Continuous fun L : (ℤ → ℝ) → ℝ => L a := by fun_prop
  obtain ⟨L₁, hL₁, hmax⟩ := isCompact_invMeans.exists_isMaxOn ⟨L₀, hL₀⟩ hcont.continuousOn
  have hle : ∀ L ∈ invMeans, L a ≤ L₁ a := fun L hL => hmax hL
  have hcomp : IsCompact (invMeans ∩ {L | L a = L₁ a}) :=
    isCompact_invMeans.inter_right (isClosed_eq hcont continuous_const)
  obtain ⟨L, hL⟩ := hcomp.extremePoints_nonempty ⟨L₁, hL₁, rfl⟩
  have hLa : L a = L₁ a := hL.1.2
  refine ⟨L, ⟨hL.1.1, ?_⟩, by rw [hLa]; exact h₀.trans_le (hle _ hL₀)⟩
  intro x hx y hy hxy
  obtain ⟨s, t, hs, ht, hst, he⟩ := id hxy
  have hea : s * x a + t * y a = L₁ a := by
    rw [← hLa, ← he]
    rfl
  have hsum : s * L₁ a + t * L₁ a = L₁ a := by rw [← add_mul, hst, one_mul]
  have hxa := hle x hx
  have hya := hle y hy
  have h1 : x a = L₁ a := by
    refine le_antisymm hxa (le_of_mul_le_mul_left ?_ hs)
    linarith [mul_le_mul_of_nonneg_left hya ht.le]
  have h2 : y a = L₁ a := by
    refine le_antisymm hya (le_of_mul_le_mul_left ?_ ht)
    linarith [mul_le_mul_of_nonneg_left hxa hs.le]
  exact hL.2 ⟨hx, h1⟩ ⟨hy, h2⟩ hxy

private lemma shift_eq {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans) (k : ℤ) (u : ℤ → ℝ) :
    L (fun n => u (n + k)) = L u := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [← ih, ← hL.2.2.1 fun n => u (n + k)]
    congr 1
    funext n
    congr 1
    ring
  | pred k ih =>
    rw [← ih, ← hL.2.2.1 fun n => u (n + (-k - 1))]
    congr 1
    funext n
    congr 1
    ring

/-- Extreme invariant means are ergodic: averaged correlations factor. -/
private lemma tendsto_avg {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) {u w : ℤ → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) (hw : Bdd w) (U : Ultrafilter ℕ)
    (hU : (U : Filter ℕ) ≤ atTop) :
    Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, L (fun m => u (m + k) * w m)) U
      (𝓝 (L u * L w)) := by
  obtain ⟨hLI, hext⟩ := hL
  obtain ⟨hP, h1, hinv, h0⟩ := id hLI
  have hu : Bdd u := bdd_of_mem hu0 hu1
  have hLu0 : 0 ≤ L u := hP.nonneg hu hu0
  have hLu1 : L u ≤ 1 := h1 ▸ hP.mono hu (bdd_const 1) hu1
  have hterm : ∀ k : ℕ, IsPos fun w : ℤ → ℝ => L fun m => u (m + k) * w m := fun k =>
    hP.mulLeft (hu.comp fun m => m + (k : ℤ)) fun i => hu0 _
  have hmass : ∀ k : ℕ, L (fun m => u (m + k) * 1) = L u := fun k => by
    simpa using shift_eq hLI k u
  obtain ⟨Φ, hΦ, hlim, hΦ0⟩ := exists_limit U
    (fun N w => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, L (fun m => u (m + k) * w m))
    (fun N => IsPos.avg hterm N)
    (fun N => avg_le zero_le_one (fun k => by simpa only [hmass k] using hLu1) N)
  have hΦ1 : Φ (fun _ => 1) = L u := by
    refine tendsto_nhds_unique (hlim _ (bdd_const 1)) ?_
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hU (eventually_gt_atTop 0)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : 0 < N := hN
      positivity
    simp only [hmass, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    field_simp
  have hΦle : ∀ w : ℤ → ℝ, Bdd w → (∀ i, 0 ≤ w i) → Φ w ≤ L w := by
    intro w hw hw0
    refine le_of_tendsto (hlim w hw) (Filter.Eventually.of_forall fun N => ?_)
    refine avg_le (hP.nonneg hw hw0) (fun k => ?_) N
    exact hP.mono ((hu.comp fun m => m + (k : ℤ)).mul hw) hw fun i =>
      mul_le_of_le_one_left (hw0 i) (hu1 _)
  have hΦinv : ∀ w : ℤ → ℝ, Φ (fun n => w (n + 1)) = Φ w := by
    intro w
    by_cases hw : Bdd w
    · have hw' : Bdd fun n => w (n + 1) := hw.comp fun n => n + 1
      obtain ⟨E, hE⟩ := id hw
      have hE0 : 0 ≤ E := (abs_nonneg _).trans (hE 0)
      let a : ℕ → ℝ := fun k => L fun m => u (m + ((k : ℤ) - 1)) * w m
      have ha : ∀ k, |a k| ≤ E := by
        intro k
        have := hP.abs_le (u := fun m => u (m + ((k : ℤ) - 1)) * w m) (C := E) fun i => by
          rw [abs_mul, abs_of_nonneg (hu0 _)]
          exact (mul_le_of_le_one_left (abs_nonneg _) (hu1 _)).trans (hE i)
        rwa [h1, mul_one] at this
      have hdiff : Tendsto (fun N : ℕ =>
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, L (fun m => u (m + k) * w (m + 1)) -
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, L (fun m => u (m + k) * w m)) U (𝓝 0) := by
        have hz : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (2 * E)) U (𝓝 0) := by
          simpa using ((tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU).mul_const (2 * E)
        refine squeeze_zero_norm (fun N => ?_) hz
        have e : ∀ k : ℕ, L (fun m => u (m + k) * w (m + 1)) -
            L (fun m => u (m + k) * w m) = a k - a (k + 1) := by
          intro k
          have e1 : L (fun m => u (m + k) * w (m + 1)) = a k := by
            change _ = L fun m => u (m + ((k : ℤ) - 1)) * w m
            rw [← hinv fun m => u (m + ((k : ℤ) - 1)) * w m]
            congr 1
            funext m
            congr 2
            ring
          have e2 : L (fun m => u (m + k) * w m) = a (k + 1) := by
            simp [a]
          rw [e1, e2]
        rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.sum_congr rfl fun k _ => e k,
          Finset.sum_range_sub', Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (abs_sub _ _).trans (by linarith [ha 0, ha N])
      have := tendsto_nhds_unique hdiff ((hlim _ hw').sub (hlim _ hw))
      linarith
    · rw [hΦ0 w hw, hΦ0]
      intro h
      exact hw (by simpa using h.comp fun n => n - 1)
  have hplus : (fun w => L w + (Φ w - L u * L w)) ∈ invMeans := by
    refine ⟨⟨fun hv hw => ?_, fun c v hv => ?_, fun hv hv0 => ?_⟩, ?_, fun v => ?_, fun v hv => ?_⟩
    · simp only [hP.add hv hw, hΦ.add hv hw]
      ring
    · simp only [hP.smul c hv, hΦ.smul c hv]
      ring
    · nlinarith [hP.nonneg hv hv0, hΦ.nonneg hv hv0, hLu1]
    · simp only [hΦ1, h1]
      ring
    · simp only [hinv v, hΦinv v]
    · simp only [h0 v hv, hΦ0 v hv]
      ring
  have hminus : (fun w => L w - (Φ w - L u * L w)) ∈ invMeans := by
    refine ⟨⟨fun hv hw => ?_, fun c v hv => ?_, fun hv hv0 => ?_⟩, ?_, fun v => ?_, fun v hv => ?_⟩
    · simp only [hP.add hv hw, hΦ.add hv hw]
      ring
    · simp only [hP.smul c hv, hΦ.smul c hv]
      ring
    · nlinarith [hP.nonneg hv hv0, hΦle _ hv hv0, hLu0]
    · simp only [hΦ1, h1]
      ring
    · simp only [hinv v, hΦinv v]
    · simp only [h0 v hv, hΦ0 v hv]
      ring
  have hseg := hext hplus hminus ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by
    funext w
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring⟩
  have hE := congrFun hseg w
  have : Φ w = L u * L w := by linarith
  exact this ▸ hlim w hw

/-- Uniform averages of translates of `u` whose second moment is almost `L u ^ 2`. -/
private lemma exists_avg {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) {u : ℤ → ℝ}
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1) {ε : ℝ} (hε : 0 < ε) :
    ∃ r : ℕ, 0 < r ∧ ∃ s : Fin r → ℤ,
      L (fun m => (∑ i, u (m + s i)) ^ 2) ≤ (r : ℝ) ^ 2 * (L u ^ 2 + ε) := by
  have hLI := hL.1
  obtain ⟨hP, h1, -, -⟩ := id hLI
  have hu : Bdd u := bdd_of_mem hu0 hu1
  let S : Set ℝ := {x | ∃ r : ℕ, 0 < r ∧ ∃ s : Fin r → ℤ,
    x = L fun m => ((r : ℝ)⁻¹ * ∑ i, u (m + s i)) ^ 2}
  have hbdd : ∀ (r : ℕ) (s : Fin r → ℤ), Bdd fun m => (r : ℝ)⁻¹ * ∑ i, u (m + s i) :=
    fun r s => (Bdd.sum _ fun i => hu.comp fun m => m + s i).smul _
  have hSb : BddBelow S := by
    refine ⟨0, ?_⟩
    rintro x ⟨r, -, s, rfl⟩
    exact hP.nonneg (hbdd r s).sq fun _ => sq_nonneg _
  have hSn : S.Nonempty := ⟨_, 1, one_pos, fun _ => 0, rfl⟩
  obtain ⟨x, ⟨r, hr, s, rfl⟩, hx⟩ := exists_lt_of_csInf_lt hSn
    (show sInf S < sInf S + ε / 2 by linarith)
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  refine ⟨r, hr, s, ?_⟩
  let b : ℤ → ℝ := fun m => (r : ℝ)⁻¹ * ∑ i, u (m + s i)
  have hb : Bdd b := hbdd r s
  have hb0 : ∀ m, 0 ≤ b m := fun m =>
    mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ => hu0 _)
  have hb1 : ∀ m, b m ≤ 1 := by
    intro m
    change (r : ℝ)⁻¹ * ∑ i, u (m + s i) ≤ 1
    rw [inv_mul_le_iff₀ hr']
    simpa using Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) => hu1 (m + s i)
  have hLb : L b = L u := by
    change L (fun m => (r : ℝ)⁻¹ * ∑ i, u (m + s i)) = L u
    rw [hP.smul _ (Bdd.sum _ fun i => hu.comp fun m => m + s i),
      hP.sum _ fun i => hu.comp fun m => m + s i]
    simp only [shift_eq hLI, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  have hcor : ∀ k : ℕ, sInf S - ε / 2 ≤ L fun m => b (m + k) * b m := by
    intro k
    have hbk : Bdd fun m => b (m + k) := hb.comp fun m => m + (k : ℤ)
    have hmem : L (fun m => (1 / 2 * (b (m + k) + b m)) ^ 2) ∈ S := by
      refine ⟨r + r, by omega, Fin.append (fun i => k + s i) s, ?_⟩
      congr 1
      funext m
      congr 1
      simp only [Fin.sum_univ_add, Fin.append_left, Fin.append_right, b, add_assoc]
      push_cast
      field_simp
      ring
    have h2 := csInf_le hSb hmem
    have e : (fun m => (1 / 2 * (b (m + k) + b m)) ^ 2) =
        fun m => 1 / 4 * b (m + k) ^ 2 + (1 / 2 * (b (m + k) * b m) + 1 / 4 * b m ^ 2) := by
      funext m
      ring
    rw [e, hP.add (hbk.sq.smul _) (((hbk.mul hb).smul _).add (hb.sq.smul _)),
      hP.add ((hbk.mul hb).smul _) (hb.sq.smul _), hP.smul _ hbk.sq, hP.smul _ (hbk.mul hb),
      hP.smul _ hb.sq, shift_eq hLI k fun m => b m ^ 2] at h2
    have hx' : L (fun m => b m ^ 2) < sInf S + ε / 2 := hx
    linarith
  have hlim := tendsto_avg hL hb0 hb1 hb (hyperfilter ℕ) Nat.hyperfilter_le_atTop
  have hge : sInf S - ε / 2 ≤ L b * L b := by
    refine ge_of_tendsto hlim ?_
    filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop 0)] with N hN
    have hN' : (0 : ℝ) < N := by exact_mod_cast hN
    rw [le_inv_mul_iff₀ hN']
    simpa only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] using
      Finset.sum_le_sum fun k (_ : k ∈ Finset.range N) => hcor k
  have e : (fun m => (∑ i, u (m + s i)) ^ 2) = fun m => (r : ℝ) ^ 2 * b m ^ 2 := by
    funext m
    simp only [b]
    field_simp
  rw [e, hP.smul _ hb.sq]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hx' : L (fun m => b m ^ 2) < sInf S + ε / 2 := hx
  rw [hLb] at hge
  linarith [pow_two (L u)]

/-- The iterated mean on pairs of integers, the second coordinate averaged first. -/
private def prodL (L : (ℤ → ℝ) → ℝ) (G : ℤ × ℤ → ℝ) : ℝ := L fun m => L fun n => G (m, n)

private lemma bdd_inner {L : (ℤ → ℝ) → ℝ} (hL : IsPos L) {G : ℤ × ℤ → ℝ} (hG : Bdd G) :
    Bdd fun m => L fun n => G (m, n) := by
  obtain ⟨C, hC⟩ := hG
  exact ⟨C * L fun _ => 1, fun m => hL.abs_le fun n => hC (m, n)⟩

private lemma isPos_prodL {L : (ℤ → ℝ) → ℝ} (hL : IsPos L) : IsPos (prodL L) where
  add {u v} hu hv := by
    unfold prodL
    rw [← hL.add (bdd_inner hL hu) (bdd_inner hL hv)]
    congr 1
    funext m
    exact hL.add (hu.comp fun n => (m, n)) (hv.comp fun n => (m, n))
  smul c u hu := by
    unfold prodL
    rw [← hL.smul c (bdd_inner hL hu)]
    congr 1
    funext m
    exact hL.smul c (hu.comp fun n => (m, n))
  nonneg hu h := hL.nonneg (bdd_inner hL hu) fun m =>
    hL.nonneg (hu.comp fun n => (m, n)) fun n => h (m, n)

private lemma prodL_one {L : (ℤ → ℝ) → ℝ} (h1 : L (fun _ => 1) = 1) :
    prodL L (fun _ => 1) = 1 := by
  simp only [prodL, h1]

private lemma prodL_mul {L : (ℤ → ℝ) → ℝ} (hL : IsPos L) {u v : ℤ → ℝ} (hu : Bdd u)
    (hv : Bdd v) : prodL L (fun p => u p.1 * v p.2) = L u * L v := by
  simp only [prodL, hL.smul _ hv]
  simp only [mul_comm _ (L v)]
  exact hL.smul _ hu

private lemma prodL_shift {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans) (k : ℤ) (G : ℤ × ℤ → ℝ) :
    prodL L (fun p => G (p.1 + k, p.2 - k)) = prodL L G := by
  unfold prodL
  rw [← shift_eq hL k fun m => L fun n => G (m, n)]
  congr 1
  funext m
  simpa [sub_eq_add_neg] using shift_eq hL (-k) fun n => G (m + k, n)

private lemma bdd_simple {α : Type*} [Finite α] (φ : ℤ → α) (g : α → α → ℝ) :
    Bdd fun p : ℤ × ℤ => g (φ p.1) (φ p.2) :=
  bdd_of_finite (fun c : α × α => g c.1 c.2) fun p : ℤ × ℤ => (φ p.1, φ p.2)

private lemma prodL_swap {L : (ℤ → ℝ) → ℝ} (hL : IsPos L) {α : Type*} [Finite α]
    (φ : ℤ → α) (g : α → α → ℝ) :
    prodL L (fun p => g (φ p.2) (φ p.1)) = prodL L fun p => g (φ p.1) (φ p.2) := by
  classical
  cases nonempty_fintype α
  let x : α → ℤ → ℝ := fun a m => if φ m = a then 1 else 0
  have hx : ∀ a, Bdd (x a) := fun a => bdd_of_finite (fun c => if c = a then 1 else 0) φ
  have e1 : (fun p : ℤ × ℤ => g (φ p.1) (φ p.2)) =
      fun p => ∑ c : α × α, g c.1 c.2 * (x c.1 p.1 * x c.2 p.2) := by
    funext p
    simp [x, Fintype.sum_prod_type]
  have e2 : (fun p : ℤ × ℤ => g (φ p.2) (φ p.1)) =
      fun p => ∑ c : α × α, g c.1 c.2 * (x c.2 p.1 * x c.1 p.2) := by
    funext p
    simp [x, Fintype.sum_prod_type]
  have hb : ∀ a b, Bdd fun p : ℤ × ℤ => x a p.1 * x b p.2 := fun a b =>
    ((hx a).comp Prod.fst).mul ((hx b).comp Prod.snd)
  have hP := isPos_prodL hL
  rw [e1, e2,
    hP.sum (u := fun (c : α × α) (p : ℤ × ℤ) => g c.1 c.2 * (x c.2 p.1 * x c.1 p.2)) _
      fun c => (hb c.2 c.1).smul _,
    hP.sum (u := fun (c : α × α) (p : ℤ × ℤ) => g c.1 c.2 * (x c.1 p.1 * x c.2 p.2)) _
      fun c => (hb c.1 c.2).smul _]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hP.smul _ (hb _ _), hP.smul _ (hb _ _), prodL_mul hL (hx _) (hx _),
    prodL_mul hL (hx _) (hx _), mul_comm (L (x c.2))]

/-- The antisymmetric part of the form with kernel `f (m + n)`. -/
private def asym (L : (ℤ → ℝ) → ℝ) (f : ℤ → ℝ) (G : ℤ × ℤ → ℝ) : ℝ :=
  prodL L fun p => f (p.1 + p.2) * (G p - G p.swap)

/-- The square of the antisymmetric part is at most `K` times the mean square, for every function
of two integers that factors through a finite colouring of each. -/
private def Bound (L : (ℤ → ℝ) → ℝ) (f : ℤ → ℝ) (K : ℝ) : Prop :=
  ∀ (α : Type) [Fintype α] (φ : ℤ → α) (g : α → α → ℝ),
    asym L f (fun p => g (φ p.1) (φ p.2)) ^ 2 ≤ K * prodL L fun p => g (φ p.1) (φ p.2) ^ 2

private lemma bound_four {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans) {f : ℤ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) : Bound L f 4 := by
  intro α _ φ g
  have hP := isPos_prodL hL.1
  have hG := bdd_simple φ g
  have hG' : Bdd fun p : ℤ × ℤ => g (φ p.2) (φ p.1) := hG.comp Prod.swap
  have hf : Bdd fun p : ℤ × ℤ => f (p.1 + p.2) :=
    (bdd_of_mem hf0 hf1).comp fun p : ℤ × ℤ => p.1 + p.2
  have h1 := hP.sq_le (prodL_one hL.2.1) (hf.mul (hG.sub hG'))
  refine h1.trans ?_
  have h2 : prodL L (fun p => (f (p.1 + p.2) * (g (φ p.1) (φ p.2) - g (φ p.2) (φ p.1))) ^ 2) ≤
      prodL L fun p => 2 * g (φ p.1) (φ p.2) ^ 2 + 2 * g (φ p.2) (φ p.1) ^ 2 := by
    refine hP.mono (hf.mul (hG.sub hG')).sq ((hG.sq.smul 2).add (hG'.sq.smul 2)) fun p => ?_
    rw [mul_pow]
    have h3 : f (p.1 + p.2) ^ 2 ≤ 1 := pow_le_one₀ (hf0 _) (hf1 _)
    refine (mul_le_of_le_one_left (sq_nonneg _) h3).trans ?_
    linarith [sq_nonneg (g (φ p.1) (φ p.2) + g (φ p.2) (φ p.1))]
  refine h2.trans (le_of_eq ?_)
  rw [hP.add (hG.sq.smul 2) (hG'.sq.smul 2), hP.smul _ hG.sq, hP.smul _ hG'.sq,
    prodL_swap hL.1 φ fun a b => g a b ^ 2]
  ring

/-- On a rectangle the constant improves by a factor two, by averaging over translates. -/
private lemma rect_bound {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) {f : ℤ → ℝ}
    (hf : Bdd f) {K : ℝ} (hK : 0 ≤ K) (h : Bound L f K) {α : Type} [Finite α] (φ : ℤ → α)
    (ξ ω : α → ℝ) (hξ0 : ∀ a, 0 ≤ ξ a) (hξ1 : ∀ a, ξ a ≤ 1) :
    asym L f (fun p => ξ (φ p.1) * ω (φ p.2)) ^ 2 ≤
      K / 2 * (L (fun m => ξ (φ m)) ^ 2 * L fun n => ω (φ n) ^ 2) := by
  cases nonempty_fintype α
  have hLI := hL.1
  obtain ⟨hP, h1, -, -⟩ := id hLI
  have hPP := isPos_prodL hP
  let x : ℤ → ℝ := fun m => ξ (φ m)
  let w : ℤ → ℝ := fun n => ω (φ n)
  have hx : Bdd x := bdd_of_finite ξ φ
  have hw : Bdd w := bdd_of_finite ω φ
  have hf2 : Bdd fun p : ℤ × ℤ => f (p.1 + p.2) := hf.comp fun p : ℤ × ℤ => p.1 + p.2
  have hw2 : 0 ≤ L fun n => w n ^ 2 := hP.nonneg hw.sq fun _ => sq_nonneg _
  change asym L f (fun p => x p.1 * w p.2) ^ 2 ≤ K / 2 * (L x ^ 2 * L fun n => w n ^ 2)
  refine le_of_forall_pos_le_add fun η hη => ?_
  obtain ⟨r, hr, s, hs⟩ := exists_avg hL (fun m => hξ0 (φ m)) (fun m => hξ1 (φ m))
    (ε := η / (K / 2 * (L fun n => w n ^ 2) + 1)) (by positivity)
  set ε := η / (K / 2 * (L fun n => w n ^ 2) + 1) with hεdef
  have hr' : (0 : ℝ) < r := by exact_mod_cast hr
  have hxs : ∀ k : ℤ, Bdd fun m => x (m + k) := fun k => hx.comp fun m => m + k
  have hws : ∀ k : ℤ, Bdd fun m => w (m - k) := fun k => hw.comp fun m => m - k
  have key := h (Fin r → α × α) (fun m i => (φ (m + s i), φ (m - s i)))
    fun c d => ∑ i, (ξ (c i).1 * ω (d i).2 - ω (c i).2 * ξ (d i).1)
  change asym L f (fun p => ∑ i, (x (p.1 + s i) * w (p.2 - s i) -
      w (p.1 - s i) * x (p.2 + s i))) ^ 2 ≤
    K * prodL L fun p => (∑ i, (x (p.1 + s i) * w (p.2 - s i) -
      w (p.1 - s i) * x (p.2 + s i))) ^ 2 at key
  have hb1 : ∀ k : ℤ, Bdd fun p : ℤ × ℤ => x (p.1 + k) * w (p.2 - k) := fun k =>
    ((hxs k).comp Prod.fst).mul ((hws k).comp Prod.snd)
  have hb2 : ∀ k : ℤ, Bdd fun p : ℤ × ℤ => w (p.1 - k) * x (p.2 + k) := fun k =>
    ((hws k).comp Prod.fst).mul ((hxs k).comp Prod.snd)
  have hxw : Bdd fun p : ℤ × ℤ => x p.1 * w p.2 := (hx.comp Prod.fst).mul (hw.comp Prod.snd)
  have hwx : Bdd fun p : ℤ × ℤ => w p.1 * x p.2 := (hw.comp Prod.fst).mul (hx.comp Prod.snd)
  have hA0 : asym L f (fun p => x p.1 * w p.2) =
      prodL L (fun p => f (p.1 + p.2) * (x p.1 * w p.2)) -
        prodL L fun p => f (p.1 + p.2) * (w p.1 * x p.2) := by
    rw [← hPP.sub (hf2.mul hxw) (hf2.mul hwx)]
    unfold asym
    congr 1
    funext p
    simp only [Prod.fst_swap, Prod.snd_swap]
    ring
  have hA : asym L f (fun p => ∑ i, (x (p.1 + s i) * w (p.2 - s i) -
      w (p.1 - s i) * x (p.2 + s i))) = r * (2 * asym L f fun p => x p.1 * w p.2) := by
    have e : asym L f (fun p => ∑ i, (x (p.1 + s i) * w (p.2 - s i) -
        w (p.1 - s i) * x (p.2 + s i))) = prodL L fun p => ∑ i, 2 *
          (f (p.1 + p.2) * (x (p.1 + s i) * w (p.2 - s i)) -
            f (p.1 + p.2) * (w (p.1 - s i) * x (p.2 + s i))) := by
      unfold asym
      congr 1
      funext p
      simp only [Prod.fst_swap, Prod.snd_swap]
      rw [← Finset.sum_sub_distrib, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      ring
    rw [e, hPP.sum _ fun i => ((hf2.mul (hb1 (s i))).sub (hf2.mul (hb2 (s i)))).smul 2]
    have e2 : ∀ i, prodL L (fun p => 2 *
          (f (p.1 + p.2) * (x (p.1 + s i) * w (p.2 - s i)) -
            f (p.1 + p.2) * (w (p.1 - s i) * x (p.2 + s i)))) =
        2 * asym L f fun p => x p.1 * w p.2 := by
      intro i
      rw [hPP.smul _ ((hf2.mul (hb1 (s i))).sub (hf2.mul (hb2 (s i)))),
        hPP.sub (hf2.mul (hb1 (s i))) (hf2.mul (hb2 (s i))), hA0]
      congr 2
      · rw [← prodL_shift hLI (s i) fun p => f (p.1 + p.2) * (x p.1 * w p.2)]
        congr 1
        funext p
        simp only [add_add_sub_cancel]
      · rw [← prodL_shift hLI (-s i) fun p => f (p.1 + p.2) * (w p.1 * x p.2)]
        congr 1
        funext p
        simp only [← sub_eq_add_neg, sub_neg_eq_add, sub_add_add_cancel]
    simp only [e2, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hB : prodL L (fun p => (∑ i, (x (p.1 + s i) * w (p.2 - s i) -
      w (p.1 - s i) * x (p.2 + s i))) ^ 2) ≤
      2 * ((L fun m => (∑ i, x (m + s i)) ^ 2) * L fun n => w n ^ 2) := by
    have e : (fun p : ℤ × ℤ => (∑ i, (x (p.1 + s i) * w (p.2 - s i) -
        w (p.1 - s i) * x (p.2 + s i))) ^ 2) = fun p => ∑ c : Fin r × Fin r,
          (((x (p.1 + s c.1) * x (p.1 + s c.2)) * (w (p.2 - s c.1) * w (p.2 - s c.2)) +
            (w (p.1 - s c.1) * w (p.1 - s c.2)) * (x (p.2 + s c.1) * x (p.2 + s c.2))) -
          ((x (p.1 + s c.1) * w (p.1 - s c.2)) * (w (p.2 - s c.1) * x (p.2 + s c.2)) +
            (w (p.1 - s c.1) * x (p.1 + s c.2)) * (x (p.2 + s c.1) * w (p.2 - s c.2)))) := by
      funext p
      rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
      ring
    have hxx : ∀ i j, Bdd fun m => x (m + s i) * x (m + s j) := fun i j =>
      (hxs _).mul (hxs _)
    have hww : ∀ i j, Bdd fun m => w (m - s i) * w (m - s j) := fun i j =>
      (hws _).mul (hws _)
    have hxw' : ∀ i j, Bdd fun m => x (m + s i) * w (m - s j) := fun i j =>
      (hxs _).mul (hws _)
    have hwx' : ∀ i j, Bdd fun m => w (m - s i) * x (m + s j) := fun i j =>
      (hws _).mul (hxs _)
    have hprod : ∀ {u v : ℤ → ℝ}, Bdd u → Bdd v → Bdd fun p : ℤ × ℤ => u p.1 * v p.2 :=
      fun hu hv => (hu.comp Prod.fst).mul (hv.comp Prod.snd)
    have hterm : ∀ c : Fin r × Fin r, prodL L (fun p =>
        ((x (p.1 + s c.1) * x (p.1 + s c.2)) * (w (p.2 - s c.1) * w (p.2 - s c.2)) +
            (w (p.1 - s c.1) * w (p.1 - s c.2)) * (x (p.2 + s c.1) * x (p.2 + s c.2))) -
          ((x (p.1 + s c.1) * w (p.1 - s c.2)) * (w (p.2 - s c.1) * x (p.2 + s c.2)) +
            (w (p.1 - s c.1) * x (p.1 + s c.2)) * (x (p.2 + s c.1) * w (p.2 - s c.2)))) ≤
        2 * ((L fun m => x (m + s c.1) * x (m + s c.2)) * L fun n => w n ^ 2) := by
      rintro ⟨i, j⟩
      rw [hPP.sub ((hprod (hxx i j) (hww i j)).add (hprod (hww i j) (hxx i j)))
          ((hprod (hxw' i j) (hwx' i j)).add (hprod (hwx' i j) (hxw' i j))),
        hPP.add (hprod (hxx i j) (hww i j)) (hprod (hww i j) (hxx i j)),
        hPP.add (hprod (hxw' i j) (hwx' i j)) (hprod (hwx' i j) (hxw' i j)),
        prodL_mul hP (hxx i j) (hww i j), prodL_mul hP (hww i j) (hxx i j),
        prodL_mul hP (hxw' i j) (hwx' i j), prodL_mul hP (hwx' i j) (hxw' i j)]
      have hsym : L (fun m => w (m - s i) * x (m + s j)) =
          L fun m => x (m + s i) * w (m - s j) := by
        rw [← shift_eq hLI (s i) fun m => w (m - s i) * x (m + s j),
          ← shift_eq hLI (s j) fun m => x (m + s i) * w (m - s j)]
        congr 1
        funext m
        simp only [add_sub_cancel_right]
        rw [mul_comm, add_right_comm]
      have hxx0 : 0 ≤ L fun m => x (m + s i) * x (m + s j) :=
        hP.nonneg (hxx i j) fun m => mul_nonneg (hξ0 _) (hξ0 _)
      have hwle : L (fun m => w (m - s i) * w (m - s j)) ≤ L fun n => w n ^ 2 := by
        have h2 : L (fun m => w (m - s i) * w (m - s j)) ≤
            L fun m => 1 / 2 * w (m - s i) ^ 2 + 1 / 2 * w (m - s j) ^ 2 := by
          refine hP.mono (hww i j) (((hws _).sq.smul _).add ((hws _).sq.smul _)) fun m => ?_
          linarith [sq_nonneg (w (m - s i) - w (m - s j))]
        rw [hP.add ((hws _).sq.smul _) ((hws _).sq.smul _), hP.smul _ (hws _).sq,
          hP.smul _ (hws _).sq] at h2
        have h3 : ∀ k : ℤ, L (fun m => w (m - k) ^ 2) = L fun n => w n ^ 2 := fun k => by
          simpa [sub_eq_add_neg] using shift_eq hLI (-k) fun n => w n ^ 2
        rw [h3, h3] at h2
        linarith
      rw [hsym]
      linarith [mul_le_mul_of_nonneg_left hwle hxx0,
        mul_self_nonneg (L fun m => x (m + s i) * w (m - s j))]
    have hsq : (fun m => (∑ i, x (m + s i)) ^ 2) =
        fun m => ∑ c : Fin r × Fin r, x (m + s c.1) * x (m + s c.2) := by
      funext m
      rw [pow_two, Finset.sum_mul_sum, Fintype.sum_prod_type]
    rw [e, hPP.sum _ fun c : Fin r × Fin r => ((hprod (hxx c.1 c.2) (hww c.1 c.2)).add
        (hprod (hww c.1 c.2) (hxx c.1 c.2))).sub ((hprod (hxw' c.1 c.2) (hwx' c.1 c.2)).add
          (hprod (hwx' c.1 c.2) (hxw' c.1 c.2))),
      hsq, hP.sum _ fun c : Fin r × Fin r => hxx c.1 c.2, Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_le_sum fun c _ => hterm c
  rw [hA] at key
  have h3 := key.trans (mul_le_mul_of_nonneg_left hB hK)
  have h4 : K * (2 * ((L fun m => (∑ i, x (m + s i)) ^ 2) * L fun n => w n ^ 2)) ≤
      K * (2 * ((r : ℝ) ^ 2 * (L x ^ 2 + ε) * L fun n => w n ^ 2)) := by
    gcongr
  have h5 : asym L f (fun p => x p.1 * w p.2) ^ 2 ≤
      K / 2 * ((L x ^ 2 + ε) * L fun n => w n ^ 2) := by
    have hr2 : (0 : ℝ) < 4 * r ^ 2 := by positivity
    refine le_of_mul_le_mul_left ?_ hr2
    linarith [h3.trans h4]
  have h6 : K / 2 * (ε * L fun n => w n ^ 2) ≤ η := by
    have hpos : 0 < K / 2 * (L fun n => w n ^ 2) + 1 := by positivity
    have : K / 2 * (ε * L fun n => w n ^ 2) =
        η * ((K / 2 * L fun n => w n ^ 2) / (K / 2 * (L fun n => w n ^ 2) + 1)) := by
      rw [hεdef]
      field_simp
    rw [this]
    exact mul_le_of_le_one_right hη.le ((div_le_one hpos).2 (by linarith))
  linarith

/-- The constant bounding the antisymmetric part can be halved. -/
private lemma bound_half {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) {f : ℤ → ℝ}
    (hf : Bdd f) {K : ℝ} (hK : 0 ≤ K) (h : Bound L f K) : Bound L f (K / 2) := by
  classical
  intro α _ φ g
  have hLI := hL.1
  obtain ⟨hP, h1, -, -⟩ := id hLI
  have hPP := isPos_prodL hP
  let ξ : α → α → ℝ := fun a c => if c = a then 1 else 0
  have hf2 : Bdd fun p : ℤ × ℤ => f (p.1 + p.2) := hf.comp fun p : ℤ × ℤ => p.1 + p.2
  have hx : ∀ a, Bdd fun m => ξ a (φ m) := fun a => bdd_of_finite (ξ a) φ
  have hw : ∀ a, Bdd fun m => g a (φ m) := fun a => bdd_of_finite (g a) φ
  have hξ0 : ∀ a c, 0 ≤ ξ a c := fun a c => by
    simp only [ξ]
    split_ifs <;> norm_num
  have hξ1 : ∀ a c, ξ a c ≤ 1 := fun a c => by
    simp only [ξ]
    split_ifs <;> norm_num
  have hb : ∀ a, Bdd fun p : ℤ × ℤ => ξ a (φ p.1) * g a (φ p.2) := fun a =>
    ((hx a).comp Prod.fst).mul ((hw a).comp Prod.snd)
  have hA : asym L f (fun p => g (φ p.1) (φ p.2)) =
      ∑ a, asym L f fun p => ξ a (φ p.1) * g a (φ p.2) := by
    unfold asym
    rw [← hPP.sum _ fun a => hf2.mul ((hb a).sub ((hb a).comp Prod.swap))]
    congr 1
    funext p
    rw [← Finset.mul_sum, Finset.sum_sub_distrib]
    simp [ξ]
  have hsum : ∑ a, L (fun m => ξ a (φ m)) = 1 := by
    rw [← hP.sum _ hx, ← h1]
    congr 1
    funext m
    simp [ξ]
  have hG : prodL L (fun p => g (φ p.1) (φ p.2) ^ 2) =
      ∑ a, L (fun m => ξ a (φ m)) * L fun n => g a (φ n) ^ 2 := by
    rw [Finset.sum_congr rfl fun a _ => (prodL_mul hP (hx a) (hw a).sq).symm,
      ← hPP.sum _ fun a => ((hx a).comp Prod.fst).mul ((hw a).sq.comp Prod.snd)]
    congr 1
    funext p
    simp [ξ]
  have hLx : ∀ a, 0 ≤ L fun m => ξ a (φ m) := fun a => hP.nonneg (hx a) fun _ => hξ0 _ _
  have hLw : ∀ a, 0 ≤ L fun n => g a (φ n) ^ 2 := fun a =>
    hP.nonneg (hw a).sq fun _ => sq_nonneg _
  rw [hA, hG]
  have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul Finset.univ
    (r := fun a => asym L f fun p => ξ a (φ p.1) * g a (φ p.2))
    (f := fun a => L fun m => ξ a (φ m))
    (g := fun a => K / 2 * (L (fun m => ξ a (φ m)) * L fun n => g a (φ n) ^ 2))
    (fun a _ => hLx a)
    (fun a _ => mul_nonneg (by positivity) (mul_nonneg (hLx a) (hLw a)))
    (fun a _ => (rect_bound hL hf hK h φ (ξ a) (g a) (hξ0 a) (hξ1 a)).trans (le_of_eq (by ring)))
  rwa [hsum, one_mul, ← Finset.mul_sum] at hcs

/-- The kernel `f (m + n)` defines a symmetric form for an extreme invariant mean. -/
private lemma asym_eq_zero {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) {f : ℤ → ℝ}
    (hf0 : ∀ i, 0 ≤ f i) (hf1 : ∀ i, f i ≤ 1) {α : Type} [Finite α] (φ : ℤ → α)
    (g : α → α → ℝ) : asym L f (fun p => g (φ p.1) (φ p.2)) = 0 := by
  cases nonempty_fintype α
  have h : ∀ k : ℕ, Bound L f (4 * (1 / 2) ^ k) := by
    intro k
    induction k with
    | zero => simpa using bound_four hL.1 hf0 hf1
    | succ k ih =>
      have := bound_half hL (bdd_of_mem hf0 hf1) (by positivity) ih
      rwa [show 4 * (1 / 2 : ℝ) ^ (k + 1) = 4 * (1 / 2) ^ k / 2 by ring]
  have hlim : Tendsto (fun k : ℕ => 4 * (1 / 2 : ℝ) ^ k *
      prodL L fun p => g (φ p.1) (φ p.2) ^ 2) atTop (𝓝 0) := by
    simpa using ((tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1 / 2 : ℝ)) (by norm_num)
      (by norm_num)).const_mul 4).mul_const (prodL L fun p => g (φ p.1) (φ p.2) ^ 2)
  have := ge_of_tendsto hlim (Filter.Eventually.of_forall fun k => h k α φ g)
  exact pow_eq_zero_iff two_ne_zero |>.1 (le_antisymm this (sq_nonneg _))

/-- An invariant mean vanishes on indicators of finite intervals. -/
private lemma mean_interval {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans) (k : ℕ) :
    L (fun m => if |m| ≤ (k : ℤ) then 1 else 0) = 0 := by
  obtain ⟨hP, h1, -, -⟩ := id hL
  let e : ℤ → ℤ → ℝ := fun a m => if m = a then 1 else 0
  have he0 : ∀ a m, 0 ≤ e a m := fun a m => by
    simp only [e]
    split_ifs <;> norm_num
  have he1 : ∀ a m, e a m ≤ 1 := fun a m => by
    simp only [e]
    split_ifs <;> norm_num
  have he : ∀ a, Bdd (e a) := fun a => bdd_of_mem (he0 a) (he1 a)
  have hshift : ∀ a, L (e a) = L (e 0) := by
    intro a
    rw [← shift_eq hL a (e a)]
    congr 1
    funext m
    simp [e]
  have hN : ∀ N : ℕ, N * L (e 0) ≤ 1 := by
    intro N
    have h := hP.mono (Bdd.sum (Finset.range N) fun a : ℕ => he a) (bdd_const 1) fun m => by
      have : ∑ a ∈ Finset.range N, e a m = ∑ a ∈ Finset.range N, if m = (a : ℤ) then 1 else 0 :=
        rfl
      rw [this, Finset.sum_boole]
      have hc : ((Finset.range N).filter fun a : ℕ => m = (a : ℤ)).card ≤ 1 :=
        Finset.card_le_one.2 fun a ha b hb => by
          simp only [Finset.mem_filter] at ha hb
          omega
      exact_mod_cast hc
    rw [hP.sum _ fun a : ℕ => he a, h1] at h
    simpa [hshift] using h
  have h0 : L (e 0) = 0 := by
    refine le_antisymm (le_of_not_gt fun hpos => ?_) (hP.nonneg (he 0) (he0 0))
    obtain ⟨N, hN'⟩ := exists_nat_gt (1 / L (e 0))
    rw [div_lt_iff₀ hpos] at hN'
    exact absurd (hN N) (not_le.2 hN')
  have hs : (fun m : ℤ => if |m| ≤ (k : ℤ) then (1 : ℝ) else 0) =
      fun m => ∑ a ∈ Finset.Icc (-(k : ℤ)) k, e a m := by
    funext m
    simp [e, abs_le]
  rw [hs, hP.sum _ he]
  simp [hshift, h0]

open scoped Classical in
/-- The part of `A` seen from `m` in the window of radius `k`. -/
private noncomputable def pat (A : Set ℤ) (k : ℕ) (m : ℤ) : Finset ℤ :=
  (Finset.Icc (-(k : ℤ)) k).filter fun b => b + m ∈ A

/-- No `c` with `k < |c| ≤ j` and the window pattern of `m` satisfies `c + n ∈ A`. -/
private def Bad (A : Set ℤ) (k j : ℕ) (p : ℤ × ℤ) : Prop :=
  ∀ c : ℤ, (k : ℤ) < |c| → |c| ≤ j → pat A k c = pat A k p.1 → c + p.2 ∉ A

open scoped Classical in
/-- Pairs violating the pattern condition at level `k` carry little mass for large `j`. -/
private lemma tendsto_bad {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) (A : Set ℤ)
    (k : ℕ) :
    Tendsto (fun j : ℕ => prodL L fun p =>
        A.indicator 1 (p.1 + p.2) * if Bad A k j p then 1 else 0) atTop (𝓝 0) ∧
      Tendsto (fun j : ℕ => prodL L fun p =>
        A.indicator 1 (p.1 + p.2) * if Bad A k j p.swap then 1 else 0) atTop (𝓝 0) := by
  have hLI := hL.1
  obtain ⟨hP, h1, -, -⟩ := id hLI
  have hPP := isPos_prodL hP
  let f : ℤ → ℝ := A.indicator 1
  have hf0 : ∀ i, 0 ≤ f i := fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) i
  have hf1 : ∀ i, f i ≤ 1 := fun i => Set.indicator_le_self' (fun _ _ => zero_le_one) i
  have hf : Bdd f := bdd_of_mem hf0 hf1
  have hf2 : Bdd fun p : ℤ × ℤ => f (p.1 + p.2) := hf.comp fun p : ℤ × ℤ => p.1 + p.2
  let T : Finset (Finset ℤ) := (Finset.Icc (-(k : ℤ)) k).powerset
  let N : Finset ℤ → ℕ → ℤ → Prop := fun σ j n =>
    ∀ c : ℤ, (k : ℤ) < |c| → |c| ≤ j → pat A k c = σ → c + n ∉ A
  let x : Finset ℤ → ℤ → ℝ := fun σ m => if pat A k m = σ then 1 else 0
  let y : Finset ℤ → ℕ → ℤ → ℝ := fun σ j n => if N σ j n then 1 else 0
  have hx0 : ∀ σ m, 0 ≤ x σ m := fun σ m => by
    simp only [x]
    split_ifs <;> norm_num
  have hx1 : ∀ σ m, x σ m ≤ 1 := fun σ m => by
    simp only [x]
    split_ifs <;> norm_num
  have hy0 : ∀ σ j n, 0 ≤ y σ j n := fun σ j n => by
    simp only [y]
    split_ifs <;> norm_num
  have hy1 : ∀ σ j n, y σ j n ≤ 1 := fun σ j n => by
    simp only [y]
    split_ifs <;> norm_num
  have hx : ∀ σ, Bdd (x σ) := fun σ => bdd_of_mem (hx0 σ) (hx1 σ)
  have hy : ∀ σ j, Bdd (y σ j) := fun σ j => bdd_of_mem (hy0 σ j) (hy1 σ j)
  have hxy : ∀ σ j, Bdd fun p : ℤ × ℤ => x σ p.1 * y σ j p.2 := fun σ j =>
    ((hx σ).comp Prod.fst).mul ((hy σ j).comp Prod.snd)
  have hyx : ∀ σ j, Bdd fun p : ℤ × ℤ => x σ p.2 * y σ j p.1 := fun σ j =>
    ((hx σ).comp Prod.snd).mul ((hy σ j).comp Prod.fst)
  have hanti : ∀ σ, Antitone fun j => L (y σ j) := by
    intro σ i j hij
    refine hP.mono (hy σ j) (hy σ i) fun n => ?_
    simp only [y]
    by_cases h : N σ j n
    · have h' : N σ i n := fun c hc hci => h c hc (hci.trans (by exact_mod_cast hij))
      simp [h, h']
    · rw [ite_eq_right h]
      split_ifs <;> norm_num
  have hbelow : ∀ σ, BddBelow (Set.range fun j => L (y σ j)) := fun σ =>
    ⟨0, by
      rintro _ ⟨j, rfl⟩
      exact hP.nonneg (hy σ j) (hy0 σ j)⟩
  have hrect : ∀ σ, Tendsto (fun j => prodL L fun p => f (p.1 + p.2) * (x σ p.1 * y σ j p.2))
      atTop (𝓝 0) := by
    intro σ
    have hlim : Tendsto (fun j => L (y σ j) - ⨅ i, L (y σ i)) atTop (𝓝 0) := by
      simpa using (tendsto_atTop_ciInf (hanti σ) (hbelow σ)).sub_const (⨅ i, L (y σ i))
    refine squeeze_zero (fun j => hPP.nonneg (hf2.mul (hxy σ j)) fun p =>
      mul_nonneg (hf0 _) (mul_nonneg (hx0 _ _) (hy0 _ _ _))) (fun j => ?_) hlim
    set η := L (y σ j) - ⨅ i, L (y σ i) with hη
    have hη0 : 0 ≤ η := sub_nonneg.2 (ciInf_le (hbelow σ) j)
    have hint : Bdd fun m : ℤ => if |m| ≤ (k : ℤ) then (1 : ℝ) else 0 :=
      bdd_of_mem (fun m => by split_ifs <;> norm_num) (fun m => by split_ifs <;> norm_num)
    have hbound : ∀ m, L (fun n => f (m + n) * (x σ m * y σ j n)) ≤
        (if |m| ≤ (k : ℤ) then (1 : ℝ) else 0) + η := by
      intro m
      have hfm : Bdd fun n => f (m + n) := hf.comp fun n => m + n
      have hb : Bdd fun n => f (m + n) * (x σ m * y σ j n) := hfm.mul ((hy σ j).smul _)
      split_ifs with hm
      · have : L (fun n => f (m + n) * (x σ m * y σ j n)) ≤ L fun _ => 1 :=
          hP.mono hb (bdd_const 1) fun n =>
            (mul_le_of_le_one_left (mul_nonneg (hx0 _ _) (hy0 _ _ _)) (hf1 _)).trans
              ((mul_le_of_le_one_left (hy0 _ _ _) (hx1 _ _)).trans (hy1 _ _ _))
        rw [h1] at this
        linarith
      · rw [zero_add]
        by_cases hpm : pat A k m = σ
        · obtain ⟨i, hij, hmi⟩ : ∃ i : ℕ, j ≤ i ∧ |m| ≤ (i : ℤ) :=
            ⟨max j m.natAbs, le_max_left _ _, by
              rw [Int.abs_eq_natAbs]
              exact_mod_cast le_max_right _ _⟩
          have h2 : L (fun n => f (m + n) * (x σ m * y σ j n)) ≤
              L fun n => y σ j n - y σ i n := by
            refine hP.mono hb ((hy σ j).sub (hy σ i)) fun n => ?_
            by_cases hNi : N σ i n
            · have hfz : f (m + n) = 0 :=
                Set.indicator_of_notMem (hNi m (not_le.1 hm) hmi hpm) _
              have hNj : N σ j n := fun c hc hcj => hNi c hc (hcj.trans (by exact_mod_cast hij))
              simp [y, hNi, hNj, hfz]
            · have hyi : y σ i n = 0 := ite_eq_right hNi
              rw [hyi, sub_zero]
              calc f (m + n) * (x σ m * y σ j n) ≤ 1 * (1 * y σ j n) :=
                    mul_le_mul (hf1 _) (mul_le_mul_of_nonneg_right (hx1 _ _) (hy0 _ _ _))
                      (mul_nonneg (hx0 _ _) (hy0 _ _ _)) zero_le_one
                _ = y σ j n := by ring
          rw [hP.sub (hy σ j) (hy σ i)] at h2
          have h3 := ciInf_le (hbelow σ) i
          exact h2.trans (sub_le_sub_left h3 _)
        · have hxz : x σ m = 0 := ite_eq_right hpm
          simpa [hxz, hP.zero] using hη0
    have h4 : prodL L (fun p => f (p.1 + p.2) * (x σ p.1 * y σ j p.2)) ≤
        L fun m => (if |m| ≤ (k : ℤ) then (1 : ℝ) else 0) + η :=
      hP.mono (bdd_inner hP (hf2.mul (hxy σ j))) (hint.add (bdd_const η)) hbound
    rwa [hP.add hint (bdd_const η), mean_interval hLI k, hP.const, h1, zero_add, mul_one] at h4
  have hsymm : ∀ σ j, prodL L (fun p => f (p.1 + p.2) * (x σ p.2 * y σ j p.1)) =
      prodL L fun p => f (p.1 + p.2) * (x σ p.1 * y σ j p.2) := by
    intro σ j
    have h := asym_eq_zero hL hf0 hf1 (α := Bool × Bool)
      (fun m => (decide (pat A k m = σ), decide (N σ j m)))
      fun a b => (if a.1 then 1 else 0) * if b.2 then 1 else 0
    have e : asym L f (fun p => x σ p.1 * y σ j p.2) =
        prodL L (fun p => f (p.1 + p.2) * (x σ p.1 * y σ j p.2)) -
          prodL L fun p => f (p.1 + p.2) * (x σ p.2 * y σ j p.1) := by
      rw [← hPP.sub (hf2.mul (hxy σ j)) (hf2.mul (hyx σ j))]
      simp only [asym, Prod.fst_swap, Prod.snd_swap, mul_sub]
    have h' : asym L f (fun p => x σ p.1 * y σ j p.2) = 0 := by
      simpa only [decide_eq_true_eq] using h
    linarith
  have hmem : ∀ m, pat A k m ∈ T := fun m => Finset.mem_powerset.2 (Finset.filter_subset _ _)
  have hbad : ∀ j p, (if Bad A k j p then (1 : ℝ) else 0) =
      ∑ σ ∈ T, x σ p.1 * y σ j p.2 := by
    intro j p
    rw [Finset.sum_eq_single_of_mem _ (hmem p.1)]
    · simp only [x, y, ite_true, one_mul]
      rfl
    · intro σ _ hσ
      simp [x, Ne.symm hσ]
  have hzero : Tendsto (fun j => ∑ σ ∈ T, prodL L fun p =>
      f (p.1 + p.2) * (x σ p.1 * y σ j p.2)) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum T fun σ _ => hrect σ
  constructor
  · refine hzero.congr fun j => ?_
    rw [← hPP.sum T fun σ => hf2.mul (hxy σ j)]
    congr 1
    funext p
    rw [hbad, Finset.mul_sum]
  · refine hzero.congr fun j => ?_
    rw [Finset.sum_congr rfl fun σ _ => (hsymm σ j).symm,
      ← hPP.sum T fun σ => hf2.mul (hyx σ j)]
    congr 1
    funext p
    rw [hbad, Finset.mul_sum]
    rfl

/-- Finitely many pattern conditions hold simultaneously at a common pair. -/
private lemma exists_pairs {L : (ℤ → ℝ) → ℝ} (hL : L ∈ invMeans.extremePoints ℝ) (A : Set ℤ)
    (hA : 0 < L (A.indicator 1)) :
    ∃ j : ℕ → ℕ, ∀ K : ℕ, ∃ p : ℤ × ℤ, ∀ k < K, ¬ Bad A k (j k) p ∧ ¬ Bad A k (j k) p.swap := by
  classical
  have hLI := hL.1
  obtain ⟨hP, h1, -, -⟩ := id hLI
  have hPP := isPos_prodL hP
  let f : ℤ → ℝ := A.indicator 1
  have hf0 : ∀ i, 0 ≤ f i := fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) i
  have hf1 : ∀ i, f i ≤ 1 := fun i => Set.indicator_le_self' (fun _ _ => zero_le_one) i
  have hf2 : Bdd fun p : ℤ × ℤ => f (p.1 + p.2) :=
    (bdd_of_mem hf0 hf1).comp fun p : ℤ × ℤ => p.1 + p.2
  set δ := L (A.indicator 1) with hδ
  have hmass : prodL L (fun p => f (p.1 + p.2)) = δ := by
    have : ∀ m, L (fun n => f (m + n)) = δ := fun m => by
      simpa [add_comm] using shift_eq hLI m f
    simp only [prodL, this]
    rw [hP.const, h1, mul_one]
  let W : ℕ → ℕ → ℤ × ℤ → ℝ := fun k j p => if Bad A k j p then 1 else 0
  have hW0 : ∀ k j p, 0 ≤ W k j p := fun k j p => by
    simp only [W]
    split_ifs <;> norm_num
  have hW : ∀ k j, Bdd (W k j) := fun k j => bdd_of_mem (hW0 k j) fun p => by
    simp only [W]
    split_ifs <;> norm_num
  have hj : ∀ k : ℕ, ∃ j : ℕ, prodL L (fun p => f (p.1 + p.2) * W k j p) +
      prodL L (fun p => f (p.1 + p.2) * W k j p.swap) < δ / 4 * (1 / 2) ^ k := by
    intro k
    have h := (tendsto_bad hL A k).1.add (tendsto_bad hL A k).2
    rw [add_zero] at h
    exact (h.eventually (gt_mem_nhds (by positivity))).exists
  choose j hj using hj
  refine ⟨j, fun K => ?_⟩
  by_contra hcon
  push Not at hcon
  have hWs : ∀ k, Bdd fun p : ℤ × ℤ => W k (j k) p.swap := fun k => (hW k (j k)).comp Prod.swap
  have hpt : ∀ p : ℤ × ℤ, f (p.1 + p.2) ≤ ∑ k ∈ Finset.range K,
      (f (p.1 + p.2) * W k (j k) p + f (p.1 + p.2) * W k (j k) p.swap) := by
    intro p
    obtain ⟨k, hk, hbad⟩ := hcon p
    have hone : 1 ≤ W k (j k) p + W k (j k) p.swap := by
      by_cases h : Bad A k (j k) p
      · have : W k (j k) p = 1 := ite_eq_left h
        linarith [hW0 k (j k) p.swap]
      · have : W k (j k) p.swap = 1 := ite_eq_left (hbad h)
        linarith [hW0 k (j k) p]
    refine le_trans ?_ (Finset.single_le_sum
      (f := fun k => f (p.1 + p.2) * W k (j k) p + f (p.1 + p.2) * W k (j k) p.swap)
      (fun k _ => add_nonneg (mul_nonneg (hf0 _) (hW0 _ _ _)) (mul_nonneg (hf0 _) (hW0 _ _ _)))
      (Finset.mem_range.2 hk))
    rw [← mul_add]
    exact le_mul_of_one_le_right (hf0 _) hone
  have h2 := hPP.mono hf2 (Bdd.sum (Finset.range K) fun k =>
    (hf2.mul (hW k (j k))).add (hf2.mul (hWs k))) hpt
  rw [hmass, hPP.sum _ fun k => (hf2.mul (hW k (j k))).add (hf2.mul (hWs k))] at h2
  have h3 : ∑ k ∈ Finset.range K, prodL L (fun p =>
      f (p.1 + p.2) * W k (j k) p + f (p.1 + p.2) * W k (j k) p.swap) ≤
      ∑ k ∈ Finset.range K, δ / 4 * (1 / 2) ^ k := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [hPP.add (hf2.mul (hW k (j k))) (hf2.mul (hWs k))]
    exact (hj k).le
  rw [← Finset.mul_sum] at h3
  have h4 := mul_le_mul_of_nonneg_left (sum_geometric_two_le K) (by positivity : 0 ≤ δ / 4)
  linarith

/-- The two limit sets from which the summands are chosen greedily. -/
private lemma exists_limit_sets (A : Set ℤ) (j : ℕ → ℕ)
    (h : ∀ K : ℕ, ∃ p : ℤ × ℤ, ∀ k < K, ¬ Bad A k (j k) p ∧ ¬ Bad A k (j k) p.swap) :
    ∃ X Y : Set ℤ,
      (∀ k : ℕ, ∃ c ∈ Y, (k : ℤ) < |c| ∧ ∀ b ∈ X, |b| ≤ k → b + c ∈ A) ∧
      ∀ k : ℕ, ∃ b ∈ X, (k : ℤ) < |b| ∧ ∀ c ∈ Y, |c| ≤ k → c + b ∈ A := by
  choose p hp using h
  have key : ∀ q : ℕ → ℤ × ℤ, (∀ K, ∀ k < K, ¬ Bad A k (j k) (q K)) → ∀ k : ℕ,
      ∃ c, (∀ᶠ K in (hyperfilter ℕ : Filter ℕ), c + (q K).2 ∈ A) ∧ (k : ℤ) < |c| ∧
        ∀ b, (∀ᶠ K in (hyperfilter ℕ : Filter ℕ), b + (q K).1 ∈ A) → |b| ≤ k → b + c ∈ A := by
    intro q hq k
    have hev : ∀ᶠ K in (hyperfilter ℕ : Filter ℕ), ∃ c ∈ Set.Icc (-(j k : ℤ)) (j k),
        (k : ℤ) < |c| ∧ pat A k c = pat A k (q K).1 ∧ c + (q K).2 ∈ A := by
      filter_upwards [Nat.hyperfilter_le_atTop (eventually_gt_atTop k)] with K hK
      have hb := hq K k hK
      unfold Bad at hb
      push Not at hb
      obtain ⟨c, hc, hcj, hpat, hcA⟩ := hb
      exact ⟨c, abs_le.1 hcj, hc, hpat, hcA⟩
    obtain ⟨c, -, hc⟩ := (Ultrafilter.eventually_exists_mem_iff (Set.finite_Icc _ _)).1 hev
    refine ⟨c, hc.mono fun K hK => hK.2.2, hc.exists.choose_spec.1, fun b hb hbk => ?_⟩
    obtain ⟨K, hbK, -, hpat, -⟩ := (hb.and hc).exists
    have hmem : b ∈ pat A k (q K).1 := by
      simp only [pat, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨abs_le.1 hbk, hbK⟩
    rw [← hpat] at hmem
    simp only [pat, Finset.mem_filter] at hmem
    exact hmem.2
  refine ⟨{b | ∀ᶠ K in (hyperfilter ℕ : Filter ℕ), b + (p K).1 ∈ A},
    {c | ∀ᶠ K in (hyperfilter ℕ : Filter ℕ), c + (p K).2 ∈ A}, fun k => ?_, fun k => ?_⟩
  · exact key p (fun K k hk => (hp K k hk).1) k
  · exact key (fun K => (p K).swap) (fun K k hk => (hp K k hk).2) k

/-- Greedy choice of the two infinite sets of summands among the integers. -/
private lemma exists_int_sets (A X Y : Set ℤ)
    (hY : ∀ k : ℕ, ∃ c ∈ Y, (k : ℤ) < |c| ∧ ∀ b ∈ X, |b| ≤ k → b + c ∈ A)
    (hX : ∀ k : ℕ, ∃ b ∈ X, (k : ℤ) < |b| ∧ ∀ c ∈ Y, |c| ≤ k → c + b ∈ A) :
    ∃ b c : ℕ → ℤ, Function.Injective b ∧ Function.Injective c ∧ ∀ i j, b i + c j ∈ A := by
  obtain ⟨F, hF, hr⟩ := exists_seq_of_forall_finset_exists
    (fun p : ℤ × ℤ => p.1 ∈ X ∧ p.2 ∈ Y ∧ p.1 + p.2 ∈ A)
    (fun p q => p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ p.1 + q.2 ∈ A ∧ q.1 + p.2 ∈ A) (by
      intro s hs
      let k : ℕ := s.sup fun p => max p.1.natAbs p.2.natAbs
      have hk : ∀ p ∈ s, |p.1| ≤ (k : ℤ) ∧ |p.2| ≤ (k : ℤ) := by
        intro p hp
        have h : max p.1.natAbs p.2.natAbs ≤ k :=
          Finset.le_sup (f := fun p : ℤ × ℤ => max p.1.natAbs p.2.natAbs) hp
        rw [Int.abs_eq_natAbs, Int.abs_eq_natAbs]
        exact ⟨by exact_mod_cast (le_max_left _ _).trans h,
          by exact_mod_cast (le_max_right _ _).trans h⟩
      obtain ⟨b, hbX, hbk, hb⟩ := hX k
      obtain ⟨c, hcY, hck, hc⟩ := hY (max k b.natAbs)
      have hkc : (k : ℤ) ≤ ((max k b.natAbs : ℕ) : ℤ) := by exact_mod_cast le_max_left _ _
      refine ⟨(b, c), ⟨hbX, hcY, hc b hbX ?_⟩, fun p hp => ⟨?_, ?_, ?_, ?_⟩⟩
      · rw [Int.abs_eq_natAbs]
        exact_mod_cast le_max_right _ _
      · rintro rfl
        exact absurd (hk p hp).1 (not_le.2 hbk)
      · rintro rfl
        exact absurd ((hk p hp).2.trans hkc) (not_le.2 hck)
      · exact hc p.1 (hs p hp).1 ((hk p hp).1.trans hkc)
      · simpa only [add_comm] using hb p.2 (hs p hp).2.1 (hk p hp).2)
  refine ⟨fun n => (F n).1, fun n => (F n).2, ?_, ?_, fun i j => ?_⟩
  · intro m n hmn
    rcases lt_trichotomy m n with h | h | h
    · exact absurd hmn (hr m n h).1
    · exact h
    · exact absurd hmn.symm (hr n m h).1
  · intro m n hmn
    rcases lt_trichotomy m n with h | h | h
    · exact absurd hmn (hr m n h).2.1
    · exact h
    · exact absurd hmn.symm (hr n m h).2.1
  · rcases lt_trichotomy i j with h | rfl | h
    · exact (hr i j h).2.2.1
    · exact (hF i).2.2
    · exact (hr j i h).2.2.2

/-- Translating the summands moves them from the integers to the natural numbers. -/
private lemma exists_nat_sets (A : Set ℕ) (b c : ℕ → ℤ) (hb : Function.Injective b)
    (hc : Function.Injective c) (h : ∀ i j, b i + c j ∈ ((↑) : ℕ → ℤ) '' A) :
    ∃ B C : Set ℕ, B.Infinite ∧ C.Infinite ∧ B + C ⊆ A := by
  have hnn : ∀ i j, 0 ≤ b i + c j := fun i j => by
    obtain ⟨a, -, ha⟩ := h i j
    omega
  have hcinf : {j | c 0 ≤ c j}.Infinite := by
    intro hfin
    have hcompl : {j | c 0 ≤ c j}ᶜ.Finite := by
      refine Set.Finite.of_finite_image ((Set.finite_Icc (-b 0) (c 0)).subset ?_)
        (hc.injOn (s := {j | c 0 ≤ c j}ᶜ))
      rintro _ ⟨j, hj, rfl⟩
      have h0 := hnn 0 j
      simp only [Set.mem_compl_iff, Set.mem_ofPred_eq, not_le] at hj
      exact ⟨by omega, hj.le⟩
    exact Set.infinite_univ (by simpa using hfin.union hcompl)
  refine ⟨Set.range fun i => (b i + c 0).toNat, (fun j => (c j - c 0).toNat) '' {j | c 0 ≤ c j},
    Set.infinite_range_of_injective ?_, hcinf.image ?_, ?_⟩
  · intro i j hij
    have h1 := hnn i 0
    have h2 := hnn j 0
    simp only at hij
    exact hb (by omega)
  · intro i hi j hj hij
    simp only [Set.mem_ofPred_eq] at hi hj hij
    exact hc (by omega)
  · rintro _ ⟨_, ⟨i, rfl⟩, _, ⟨j, hj, rfl⟩, rfl⟩
    obtain ⟨a, ha, hab⟩ := h i j
    have h1 := hnn i 0
    simp only [Set.mem_ofPred_eq] at hj
    have : (b i + c 0).toNat + (c j - c 0).toNat = a := by omega
    simpa only [this] using ha

/-- A set of positive upper density has positive mean for some invariant mean. -/
private lemma exists_mean (A : Set ℕ) (hA : 0 < A.upperDensity) :
    ∃ L ∈ invMeans, 0 < L ((((↑) : ℕ → ℤ) '' A).indicator 1) := by
  classical
  set f : ℤ → ℝ := (((↑) : ℕ → ℤ) '' A).indicator 1 with hfdef
  have hf0 : ∀ i, 0 ≤ f i := fun i => Set.indicator_nonneg (fun _ _ => zero_le_one) i
  have hf1 : ∀ i, f i ≤ 1 := fun i => Set.indicator_le_self' (fun _ _ => zero_le_one) i
  have hfreq : ∃ᶠ N : ℕ in atTop, N ∈ {N | A.upperDensity / 2 < A.partialDensity Set.univ N} :=
    Filter.frequently_lt_of_lt_limsup (Filter.isCoboundedUnder_le_of_le atTop (x := 0)
      fun N => by positivity) (half_lt_self hA)
  have hne := Filter.frequently_mem_iff_neBot.1 hfreq
  let U : Ultrafilter ℕ := Ultrafilter.of (atTop ⊓ 𝓟 {N | A.upperDensity / 2 <
    A.partialDensity Set.univ N})
  have hU : (U : Filter ℕ) ≤ atTop := (Ultrafilter.of_le _).trans inf_le_left
  have hUd : ∀ᶠ N in (U : Filter ℕ), A.upperDensity / 2 < A.partialDensity Set.univ N :=
    le_principal_iff.1 ((Ultrafilter.of_le _).trans inf_le_right)
  have heval : ∀ k : ℕ, IsPos fun u : ℤ → ℝ => u k := fun k =>
    ⟨fun _ _ => rfl, fun _ _ _ => rfl, fun _ h => h _⟩
  obtain ⟨L, hP, hlim, h0⟩ := exists_limit U
    (fun N (u : ℤ → ℝ) => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k)
    (fun N => IsPos.avg heval N)
    (fun N => avg_le zero_le_one (fun _ => le_rfl) N)
  have hinv0 : Tendsto (fun N : ℕ => (N : ℝ)⁻¹) U (𝓝 0) :=
    (tendsto_inv_atTop_nhds_zero_nat (𝕜 := ℝ)).mono_left hU
  refine ⟨L, ⟨hP, ?_, ?_, h0⟩, ?_⟩
  · refine tendsto_nhds_unique (hlim _ (bdd_const 1)) (tendsto_const_nhds.congr' ?_)
    filter_upwards [hU (eventually_gt_atTop 0)] with N hN
    have hN' : (N : ℝ) ≠ 0 := by
      have : 0 < N := hN
      positivity
    simp [hN']
  · intro u
    by_cases hu : Bdd u
    · have hu' : Bdd fun n => u (n + 1) := hu.comp fun n => n + 1
      obtain ⟨C, hC⟩ := id hu
      have hdiff : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u ((k : ℤ) + 1) -
          (N : ℝ)⁻¹ * ∑ k ∈ Finset.range N, u k) U (𝓝 0) := by
        have hz : Tendsto (fun N : ℕ => (N : ℝ)⁻¹ * (2 * C)) U (𝓝 0) := by
          simpa using hinv0.mul_const (2 * C)
        refine squeeze_zero_norm (fun N => ?_) hz
        have e := Finset.sum_range_sub (fun k : ℕ => u (k : ℤ)) N
        simp only [Nat.cast_add, Nat.cast_one] at e
        rw [← mul_sub, ← Finset.sum_sub_distrib, e, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (by positivity)]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact (abs_sub _ _).trans (by linarith [hC N, hC ((0 : ℕ) : ℤ)])
      have := tendsto_nhds_unique hdiff ((hlim _ hu').sub (hlim _ hu))
      linarith
    · rw [h0 u hu, h0]
      intro h
      exact hu (by simpa using h.comp fun n => n - 1)
  · refine lt_of_lt_of_le (half_pos hA) (ge_of_tendsto (hlim f (bdd_of_mem hf0 hf1)) ?_)
    filter_upwards [hUd] with N hN
    refine hN.le.trans (le_of_eq ?_)
    have e1 : ((A ∩ Set.univ) ∩ Set.Iio N) = ((Finset.range N).filter (· ∈ A) : Set ℕ) := by
      ext n
      simp [and_comm]
    have e2 : (Set.univ ∩ Set.Iio N) = (Finset.range N : Set ℕ) := by
      ext n
      simp
    have e3 : ∑ k ∈ Finset.range N, f k = ((Finset.range N).filter (· ∈ A)).card := by
      simp [hfdef, Set.indicator_apply]
    rw [Set.partialDensity, e1, e2, Set.ncard_coe_finset, Set.ncard_coe_finset, Finset.card_range,
      e3, div_eq_inv_mul]

/-- **Moreira–Richter–Robertson theorem (the Erdős sumset conjecture).** The statement that every
set $A \subseteq \mathbb{N}$ of positive upper density contains
$B + C = \{b + c \mid b \in B, c \in C\}$ for some infinite sets $B, C \subseteq \mathbb{N}$,
where the upper density of $A$ is
$\limsup_{N \to \infty} \lvert A \cap \{0, \dots, N - 1\} \rvert / N$.

Source: J. Moreira, F. K. Richter and D. Robertson, "A proof of a sumset conjecture of Erdős",
Ann. of Math. (2) 189(2) (2019), 605–652, https://doi.org/10.4007/annals.2019.189.2.4, Theorem 1.2
(numbering of arXiv:1803.00498v6), which in their words "verifies a generalization of Conjecture
1.1 to Følner sequences", their statement of the Erdős sumset conjecture. The problem is Erdős
Problem 109 in the community Erdős problem database, which lists it as the Erdős sumset conjecture
with status proved (teorth/erdosproblems, `data/problems.yaml` lines 1978–1995 at commit
3c68f89625581208d3f2b47d754403d5893ee74b,
https://github.com/teorth/erdosproblems/blob/3c68f89625581208d3f2b47d754403d5893ee74b/data/problems.yaml#L1978-L1995).
-/
public theorem sumsetInPositiveUpperDensity_holds : sumsetInPositiveUpperDensity := by
  intro A hA
  obtain ⟨L₀, hL₀, hpos₀⟩ := exists_mean A hA
  obtain ⟨L, hL, hpos⟩ := exists_extreme hL₀ hpos₀
  obtain ⟨j, hj⟩ := exists_pairs hL _ hpos
  obtain ⟨X, Y, hY, hX⟩ := exists_limit_sets _ j hj
  obtain ⟨b, c, hb, hc, h⟩ := exists_int_sets _ X Y hY hX
  exact exists_nat_sets A b c hb hc h

end MathlibExt.Combinatorics.SumsetInPositiveDensityErdosProblem109Wanted
