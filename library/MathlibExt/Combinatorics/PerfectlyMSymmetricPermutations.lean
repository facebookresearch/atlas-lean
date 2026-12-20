/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Fintype.Perm
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Logic.Equiv.Fintype

@[expose] public section

namespace MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted

/-!
# Perfectly m-symmetric permutations

Problem statement adapted from the UnsolvedMath dataset (ulamai/UnsolvedMath v1.8.0, record
`AMR-030-0034`), CC BY 4.0.

Clause inventory from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html):

- (C1) `m : ℕ` with `1 ≤ m`.
- (C2) `n : ℕ` with `m ≤ n`.
- (C3) `permN : Equiv.Perm (Fin n)` for permutations on `n` symbols.
- (C4) `permM : Equiv.Perm (Fin m)` for permutations on `m` symbols.
- (C5) Occurrence via `e : Fin m → Fin n` with `StrictMono e` and
  `∀ i j, (permM i < permM j ↔ permN (e i) < permN (e j))`.
- (C6) Count via `Nat.card` of such `e`.
- (C7) Exact value `Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))`.
- (C8) Perfectly `m`-symmetric: `1 ≤ m ∧ m ≤ n ∧ ∀ permM, count = exact value`.
- (C9) Open threshold `3 < m` (Yes for `m = 1, 2, 3` is context only).
- (C10) Existence: `∃ n, ∃ permN, perfectly m-symmetric`.
- (C11) Infinitude: `Set.Infinite` of pairs in `Sigma (fun n : ℕ => Equiv.Perm (Fin n))`
  satisfying perfectly `m`-symmetric.
- (C12) Combined question: `∀ m : ℕ, 3 < m → (existence ∧ infinitude)`.

The classical pattern reading is forced by the source formula `n!/(m!^2*(n-m)!)`, which equals
`C(n,m)/m!`.
-/

/-- Pattern occurrence from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `e` is strictly monotone and preserves relative order between `permM` and `permN`. -/
def IsPatternOccurrence (m n : ℕ) (permN : Equiv.Perm (Fin n)) (permM : Equiv.Perm (Fin m))
    (e : Fin m → Fin n) : Prop :=
  StrictMono e ∧ ∀ i j : Fin m, (permM i < permM j ↔ permN (e i) < permN (e j))

/-- Pattern count from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): number of strictly monotone embeddings giving pattern `permM` inside `permN`. -/
noncomputable def patternCount (m n : ℕ) (permN : Equiv.Perm (Fin n))
    (permM : Equiv.Perm (Fin m)) : ℕ :=
  Nat.card { e : Fin m → Fin n // IsPatternOccurrence m n permN permM e }

/-- Perfectly m-symmetric permutation from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): `1 ≤ m`, `m ≤ n`, and every `permM` has count equal to `n!/(m!^2*(n-m)!)`. -/
noncomputable def IsPerfectlyMSymmetric (m n : ℕ) (permN : Equiv.Perm (Fin n)) : Prop :=
  1 ≤ m ∧ m ≤ n ∧ ∀ permM : Equiv.Perm (Fin m),
    patternCount m n permN permM =
      Nat.factorial n / (Nat.factorial m ^ 2 * Nat.factorial (n - m))

/-- Open infinitude and existence question from [AMR-030-0034] (Cooper - Combinatorial Problems I Like (2020 snapshot), Permutations, source-order bullet 34, https://people.math.sc.edu/cooper/combprob.html): for every `m` with `3 < m`, there exists a perfectly m-symmetric permutation and infinitely many such pairs exist. -/
noncomputable def conjecture : Prop :=
  ∀ m : ℕ, 3 < m →
    ((∃ n : ℕ, ∃ permN : Equiv.Perm (Fin n), IsPerfectlyMSymmetric m n permN) ∧
      Set.Infinite
        { p : Sigma (fun n : ℕ => Equiv.Perm (Fin n)) | IsPerfectlyMSymmetric m p.1 p.2 })

/-!
## The second moment obstruction

We only need equality of the counts at `m = 4`, not their prescribed value. If the counts
are equal, a statistic summed over four-element sets of positions has the same value as its
average over all permutations, provided each summand depends only on the induced pattern.
We apply this to the square of a centred count of increasing pairs. Each term in the square
uses at most four positions, so we can share it equally among the four-sets containing them.
-/

open Equiv Finset

variable {n : ℕ}

private abbrev Block (n : ℕ) := {s : Finset (Fin n) // s.card = 4}

private def pattern (π : Perm (Fin n)) (s : Block n) : Perm (Fin 4) :=
  (Tuple.sort (π ∘ s.val.orderEmbOfFin s.property)).symm

private theorem pattern_eq_iff (π : Perm (Fin n)) (s : Block n) (q : Perm (Fin 4)) :
    pattern π s = q ↔ IsPatternOccurrence 4 n π q (s.val.orderEmbOfFin s.property) := by
  let e := s.val.orderEmbOfFin s.property
  let f := π ∘ e
  have hf : Function.Injective f := π.injective.comp e.injective
  constructor
  · rintro rfl
    refine ⟨e.strictMono, fun i j => ?_⟩
    have hs := (Tuple.monotone_sort f).strictMono_of_injective
      (hf.comp (Tuple.sort f).injective)
    simpa only [pattern, f, e, Function.comp_apply, Equiv.apply_symm_apply] using
      (hs.lt_iff_lt (a := (Tuple.sort f).symm i) (b := (Tuple.sort f).symm j)).symm
  · rintro ⟨_, h⟩
    have hq : StrictMono (f ∘ q.symm) := by
      intro i j hij
      exact (h _ _).mp (by simpa using hij)
    have he : q.symm = Tuple.sort f := Equiv.ext <| fun i =>
      hf (congrFun (Tuple.comp_sort_eq_comp_iff_monotone.mpr hq.monotone) i)
    exact (congrArg Equiv.symm he).symm

private theorem card_pattern_fiber (π : Perm (Fin n)) (q : Perm (Fin 4)) :
    Fintype.card {s : Block n // pattern π s = q} = patternCount 4 n π q := by
  rw [← Nat.card_eq_fintype_card]
  let g : {s : Block n // pattern π s = q} →
      {e : Fin 4 → Fin n // IsPatternOccurrence 4 n π q e} := fun s =>
    ⟨s.val.val.orderEmbOfFin s.val.property, (pattern_eq_iff π s.val q).mp s.property⟩
  apply Nat.card_congr (Equiv.ofBijective g _)
  constructor
  · intro s t h
    apply Subtype.ext
    apply Subtype.ext
    simpa only [g, image_orderEmbOfFin_univ] using
      congrArg (fun e => univ.image e) (congrArg Subtype.val h)
  · rintro ⟨e, he⟩
    have hc : (univ.image e).card = 4 := by
      rw [card_image_of_injective _ he.1.injective, card_fin]
    have h := orderEmbOfFin_unique hc (fun i => mem_image_of_mem e (mem_univ i)) he.1
    exact ⟨⟨⟨univ.image e, hc⟩, (pattern_eq_iff π _ q).mpr (h ▸ he)⟩, Subtype.ext h.symm⟩

-- Group the four-sets by their induced patterns. At least one pattern occurs, so the
-- common multiplicity is nonzero even though the prescribed count uses natural division.
private theorem sum_patterns_zero {π : Perm (Fin n)} (hπ : IsPerfectlyMSymmetric 4 n π)
    (f : Perm (Fin 4) → ℚ) (hf : ∑ s, f (pattern π s) = 0) : ∑ q, f q = 0 := by
  obtain ⟨t, _, ht⟩ := exists_subset_card_eq (s := (univ : Finset (Fin n)))
    (show 4 ≤ _ from (card_fin n).symm ▸ hπ.2.1)
  let s : Block n := ⟨t, ht⟩
  let c := patternCount 4 n π (pattern π s)
  have hc : c ≠ 0 := by
    rw [show c = _ from (card_pattern_fiber π (pattern π s)).symm]
    exact (Fintype.card_pos_iff.mpr ⟨⟨s, rfl⟩⟩).ne'
  have he (q : Perm (Fin 4)) : Fintype.card {s : Block n // pattern π s = q} = c :=
    (card_pattern_fiber π q).trans ((hπ.2.2 q).trans (hπ.2.2 _).symm)
  rw [← Fintype.sum_fiberwise' (pattern π) f] at hf
  simp only [sum_const, card_univ, he, nsmul_eq_mul, ← mul_sum] at hf
  exact (mul_eq_zero.mp hf).resolve_left (Nat.cast_ne_zero.mpr hc)

-- Precomposing with a permutation of the selected positions permutes the pattern in the
-- same way. Thus a fixed four-set also sees each pattern equally often as π varies.
private theorem sum_perms_zero (s : Block n) (f : Perm (Fin 4) → ℚ) (hf : ∑ q, f q = 0) :
    ∑ π, f (pattern π s) = 0 := by
  let e := s.val.orderEmbOfFin s.property
  have shift (q : Perm (Fin 4)) :
      ∑ π, f (pattern π s * q) = ∑ π, f (pattern π s) := by
    obtain ⟨σ, hσ⟩ := Perm.exists_extending_pair e (e ∘ q) e.injective
      (e.injective.comp q.injective)
    refine Fintype.sum_equiv (Equiv.mulRight σ) _ _ fun π => congrArg f ?_
    symm
    apply (pattern_eq_iff _ _ _).mpr
    refine ⟨e.strictMono, fun i j => ?_⟩
    change pattern π s (q i) < pattern π s (q j) ↔ π (σ (e i)) < π (σ (e j))
    rw [hσ, hσ]
    exact ((pattern_eq_iff π s _).mp rfl).2 _ _
  have h : ∑ q : Perm (Fin 4), ∑ π, f (pattern π s * q) = 0 := by
    rw [sum_comm]
    exact sum_eq_zero fun π _ => (Equiv.sum_comp (Equiv.mulLeft (pattern π s)) f).trans hf
  simp only [shift, sum_const, card_univ, nsmul_eq_mul] at h
  exact (mul_eq_zero.mp h).resolve_left (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)

private def rising (π : Perm (Fin n)) (i j : Fin n) : ℚ :=
  if i < j ∧ π i < π j then 1 else 0

-- The parameter N is the ambient size, even when computing on a pattern of size four.
private def portion (N : ℕ) (x : ℚ) (π : Perm (Fin n)) (s : Finset (Fin n)) : ℚ :=
  ∑ i ∈ s, ∑ j ∈ s, ∑ k ∈ s, ∑ l ∈ s,
    let r := ({i, j, k, l} : Finset (Fin n)).card
    (rising π i j - x) * (rising π k l - x) / (N - r).choose (4 - r)

private theorem portion_pattern (x : ℚ) (π : Perm (Fin n)) (s : Block n) :
    portion n x (pattern π s) univ = portion n x π s.val := by
  let e := s.val.orderEmbOfFin s.property
  have hr (i j : Fin 4) : rising (pattern π s) i j = rising π (e i) (e j) := by
    have h := ((pattern_eq_iff π s _).mp rfl).2 i j
    simp only [rising, e, h, OrderEmbedding.lt_iff_lt]
  have hc (i j k l : Fin 4) :
      ({e i, e j, e k, e l} : Finset (Fin n)).card = ({i, j, k, l} : Finset (Fin 4)).card := by
    simpa only [image_insert, image_singleton] using
      card_image_of_injective {i, j, k, l} e.injective
  have hs : univ.image e = s.val := image_orderEmbOfFin_univ _ _
  conv_rhs => rw [← hs]
  simp only [portion, sum_image e.injective.injOn, hr, hc]

private theorem sum_portion (hn : 4 ≤ n) (x : ℚ) (π : Perm (Fin n)) :
    ∑ s : Block n, portion n x (pattern π s) univ =
      (∑ i, ∑ j, (rising π i j - x)) ^ 2 := by
  simp_rw [portion_pattern]
  rw [← sum_subtype (univ.powersetCard 4) (by simp) (portion n x π)]
  let term (i j k l : Fin n) :=
    let r := ({i, j, k, l} : Finset (Fin n)).card
    (rising π i j - x) * (rising π k l - x) / (n - r).choose (4 - r)
  calc
    _ = ∑ s ∈ univ.powersetCard 4, ∑ i, ∑ j, ∑ k, ∑ l,
          if ({i, j, k, l} : Finset (Fin n)) ⊆ s then term i j k l else 0 := by
        refine sum_congr rfl fun s _ => ?_
        simp only [insert_subset_iff, singleton_subset_iff, ite_and, sum_ite_irrel,
          sum_const_zero, sum_ite_mem, univ_inter, portion, term]
    _ = _ := by
        simp only [sq, sum_mul]
        simp only [mul_sum]
        rw [sum_comm]
        refine sum_congr rfl fun i _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun j _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        rw [sum_comm]
        refine sum_congr rfl fun l _ => ?_
        rw [← sum_filter, sum_const, nsmul_eq_mul,
          card_filter_powersetCard_subset _ _ _ (subset_univ _) card_le_four, card_fin]
        unfold term
        apply mul_div_cancel₀
        exact Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.sub_le_sub_right hn _)).ne'

-- Carried source audit `AMR-030-0034` (see the Moved/ record).

/--
Resolved false: Refuted. Beniamini-Lavee-Linial Theorem 2: no k-balanced permutations exist for
k>=4 (every k-pattern occurring C(n,k)/k! times). In the Lean definition (m<=n, every m-pattern
count equals Nat floor of n!/(m!^2 (n-m)!)), counts over all m-patterns sum to C(n,m), so
equality with the floor forces divisibility. The definition is then exactly m-balanced (n=m is
excluded automatically). So for m=4 there is no witness and the universal
existence-and-infinitude claim is false. This records external mathematics; no external Lean
proof was replayed or imported by this migration. Source: G. Beniamini, N. Lavee, N. Linial, How
balanced can permutations be?, Combinatorica (2024), https://arxiv.org/abs/2306.16954. Moved
from `OpenConjectures/Combinatorics/PerfectlyMSymmetricPermutations`.
-/
public theorem conjecture_refuted : ¬ conjecture := by
  intro h
  obtain ⟨n, π, hπ⟩ := (h 4 (by decide)).1
  have hn := hπ.2.1
  have hn' : (n : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let x := (∑ i, ∑ j, rising π i j) / n / n
  let f := fun q : Perm (Fin 4) => portion n x q univ
  have hf : ∑ q, f q = 0 := by
    apply sum_patterns_zero hπ
    unfold f
    rw [sum_portion hn]
    simp only [sum_sub_distrib, sum_const, card_fin, nsmul_eq_mul, x,
      mul_div_cancel₀ _ hn', sub_self, zero_pow (by decide : 2 ≠ 0)]
  have hz : ∑ σ : Perm (Fin n), (∑ i, ∑ j, (rising σ i j - x)) ^ 2 = 0 := by
    simp_rw [← sum_portion hn]
    rw [sum_comm]
    exact sum_eq_zero fun s _ => sum_perms_zero s f hf
  have he (σ : Perm (Fin n)) : ∑ i, ∑ j, rising σ i j = ∑ _i : Fin n, ∑ _j : Fin n, x := by
    have hs := (sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hz σ (mem_univ _)
    simpa only [sq_eq_zero_iff, sum_sub_distrib, sub_eq_zero] using hs
  -- The identity has an increasing pair and the reversal has none.
  have hr : ∑ i, ∑ j, rising (1 : Perm (Fin n)) i j = 0 := by
    rw [he, ← he Fin.revPerm]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    exact ite_eq_right fun hij => (Fin.rev_lt_rev.mp hij.2).not_gt hij.1
  have hp : 0 < ∑ i, ∑ j, rising (1 : Perm (Fin n)) i j := by
    have hnn (i j : Fin n) : 0 ≤ rising 1 i j := by unfold rising; split <;> simp
    refine sum_pos' (fun i _ => sum_nonneg fun j _ => hnn i j)
      ⟨⟨0, by omega⟩, mem_univ _, sum_pos' (fun j _ => hnn _ j) ?_⟩
    refine ⟨⟨1, by omega⟩, mem_univ _, ?_⟩
    simp [rising, Fin.mk_lt_mk]
  exact hp.ne' hr

end MathlibExt.Combinatorics.PerfectlyMSymmetricPermutationsWanted
