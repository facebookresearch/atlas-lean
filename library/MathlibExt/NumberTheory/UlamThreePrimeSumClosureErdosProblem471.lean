/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Ulam's three-prime closure process (Erdős Problem 471)

Erdős Problem 471 (Ulam): starting from a finite set of primes `Q₀`, let `Qᵢ₊₁` be `Qᵢ` together
with every prime that is a sum of three distinct elements of `Qᵢ`. Is there `Q₀` for which the `Qᵢ`
become arbitrarily large?

The proof below controls the weight of missing primes in reduced residue classes.
A finite set containing a sufficiently long initial segment of the primes cannot be
closed under the three-input operation. Thus every step strictly increases its
cardinality. The theorem docstring records the original resolution by Vinogradov's
theorem.
-/

module

public import Mathlib.Data.Finset.Prod
public import Mathlib.Data.Nat.Prime.Defs
import MathlibExt.NumberTheory.PrimeClosure.MissingMass
import Mathlib.Tactic

@[expose] public section

namespace MathlibExt.NumberTheory.UlamThreePrimeSumClosureErdosProblem471Wanted

/-!
Source: T. F. Bloom, Erdős Problems, Problem #471, https://www.erdosproblems.com/471 (status
PROVED). UnsolvedMath record UM-30006886 (`EP-471`), dataset ulamai/UnsolvedMath v1.8.0, CC BY 4.0.

`Qᵢ = ulamStep^[i] Q₀`; "arbitrarily large" is unbounded cardinality. Ulam's specific question about
`Q₀ = {3, 5, 7, 11}` appears in the page commentary, not in the recorded problem.
-/

/-- One step of Ulam's process: `Q` together with every prime that is the sum of three distinct
elements of `Q`. -/
def ulamStep (Q : Finset ℕ) : Finset ℕ :=
  Q ∪ ((Q ×ˢ Q ×ˢ Q).filter fun t => t.1 ≠ t.2.1 ∧ t.1 ≠ t.2.2 ∧ t.2.1 ≠ t.2.2 ∧
    (t.1 + t.2.1 + t.2.2).Prime).image fun t => t.1 + t.2.1 + t.2.2

/-- Erdős Problem 471: some finite set `Q₀` of primes has `Qᵢ = ulamStep^[i] Q₀` of unbounded
size. -/
def threePrimeSumClosureUnbounded : Prop :=
  ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧ ∀ M : ℕ, ∃ i : ℕ, M ≤ (ulamStep^[i] Q).card

section

open Finset MathlibExt.NumberTheory.PrimeClosure MathlibExt.NumberTheory.GreenTao

private theorem seed_exists : ∃ Q : Finset ℕ, (∀ q ∈ Q, q.Prime) ∧
    ∀ S : Finset ℕ, Q ⊆ S → ClosedSums S → False := by
  let c := min (majorantScale 1) 1
  let d := c / 1000
  let ε := d ^ 4 * c ^ 2 / 50000000
  have hc : 0 < c := lt_min (majorantScale_pos 1) one_pos
  have hd : 0 < d := by unfold d; positivity
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨W, K, hw, hk, H⟩ :=
    propagation_bounds hc (min_le_right ..) (min_le_left ..) hd he
  obtain ⟨j, hj⟩ := exists_nat_gt (2 / ε ^ 2)
  let J := max K j
  have hε : 2 ≤ ε ^ 2 * J := by
    rw [mul_comm]
    exact (div_le_iff₀ (by positivity)).mp (hj.le.trans (Nat.cast_le.mpr (le_max_right ..)))
  refine ⟨(W * (10 * J) + W).primesLE, fun _ h => (Nat.mem_primesLE.mp h).2, ?_⟩
  intro S hsub hs
  have hm := H.missing_mass hc rfl rfl hw hk (le_max_left ..) hε hs
    (fun _ hp hp' => hsub (Nat.mem_primesLE.mpr ⟨hp, hp'⟩))
  have hb : Reduced W 1 := ⟨by decide, by omega, Nat.coprime_one_left W⟩
  let N := 10 * (K + S.sup id + 1)
  have hN : K ≤ 7 * N / 10 := by unfold N; omega
  have ht := H.third_mass hc rfl hb hk hN (hm N 1 hb)
  have hz (n) (hn : n ∈ third N) : retained S c W 1 n = 0 := by
    by_contra h
    have hle : W * n + 1 ≤ S.sup id := Finset.le_sup (f := id) (retained_support h)
    have := (mem_Ico.mp hn).1
    have h₁ := Nat.le_mul_of_pos_left n (by omega : 0 < W)
    unfold N at this
    omega
  rw [sum_eq_zero hz] at ht
  have hn : 0 < N := by unfold N; omega
  exact (by positivity : 0 < d * N).not_ge ht

private theorem closed_of_step {S : Finset ℕ} (h : ulamStep S ⊆ S) : ClosedSums S := by
  intro x hx y hy z hz hxy hxz hyz hp
  apply h
  exact mem_union.mpr (Or.inr (mem_image.mpr ⟨(x, y, z),
    mem_filter.mpr ⟨mem_product.mpr ⟨hx, mem_product.mpr ⟨hy, hz⟩⟩, hxy, hxz, hyz, hp⟩, rfl⟩))

end

/--
Resolved true: by Vinogradov's three-primes theorem there is `N` such that every prime `> N` is a
sum of three distinct smaller primes; with `Q₀` the primes up to `N`, every prime eventually enters
some `Qᵢ` (Mrazović and Kovač, and Alon, on erdosproblems.com/471). Source: T. F. Bloom, Erdős
Problems, Problem #471, https://www.erdosproblems.com/471 (status PROVED); resolution: Observation
of R. Mrazović and V. Kovač, and independently N. Alon, recorded on erdosproblems.com/471, from
Vinogradov's theorem that every large odd integer is a sum of three distinct primes,
erdosproblems.com/471: there is N such that every prime > N is a sum of three distinct smaller
primes; take Q₀ = primes ≤ N, https://www.erdosproblems.com/471.
-/
public theorem threePrimeSumClosureUnbounded_holds : threePrimeSumClosureUnbounded := by
  obtain ⟨Q, hq, hclosed⟩ := seed_exists
  refine ⟨Q, hq, fun M => ⟨M, ?_⟩⟩
  suffices Q ⊆ ulamStep^[M] Q ∧ M ≤ (ulamStep^[M] Q).card from this.2
  induction M with
  | zero => exact ⟨Finset.Subset.refl _, Nat.zero_le _⟩
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    have h : ulamStep^[i] Q ⊆ ulamStep (ulamStep^[i] Q) := Finset.subset_union_left
    have h' : ulamStep^[i] Q ⊂ ulamStep (ulamStep^[i] Q) :=
      ⟨h, fun hs => hclosed _ ih.1 (closed_of_step hs)⟩
    exact ⟨ih.1.trans h, Nat.succ_le_of_lt (ih.2.trans_lt (Finset.card_lt_card h'))⟩

end MathlibExt.NumberTheory.UlamThreePrimeSumClosureErdosProblem471Wanted
