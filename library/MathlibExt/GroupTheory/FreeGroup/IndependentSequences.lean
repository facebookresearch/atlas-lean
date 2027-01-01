/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.FreeGroup.Basic
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Finite
public import Mathlib.SetTheory.Cardinal.Continuum
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Log
import Mathlib.SetTheory.Cardinal.Free

/-!
# Independent sequences of free generators

If each sequence is eventually a basis letter and different sequences are pairwise eventually
unequal, every nonidentity free word is eventually nonidentity. In the product of free groups
of ranks $1,2,3,\ldots$, each finite-prefix cylinder contains such a family indexed by binary
streams. There is also one such family with a countable subfamily meeting every cylinder.

## References

* [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
  (§2, p. 389)][hollandMeklerShelah1985].
-/

open Filter
namespace MathlibExt.GroupTheory.IndependentSequences

open Cardinal in
/-- **Cardinality of binary streams.** The set of infinite sequences with values in a two-element
alphabet has cardinality $2^{\aleph_0}$. -/
public theorem mk_binary_stream : #(ℕ → Fin 2) = 𝔠 := by
  simp only [mk_arrow, mk_fin, mk_nat, lift_id, Nat.cast_ofNat, two_power_aleph0]

private theorem exists_fixing_support {I : Type*} (w : FreeGroup I) : ∃ s : Finset I,
    ∀ f : FreeGroup I →* FreeGroup I, (∀ i ∈ s, f (.of i) = .of i) → f w = w := by
  classical
  induction w using FreeGroup.induction_on with
  | one => exact ⟨∅, fun f _ ↦ f.map_one⟩
  | of i => exact ⟨{i}, fun _ h ↦ h i (by simp)⟩
  | inv_of i ih =>
    obtain ⟨s, hs⟩ := ih
    exact ⟨s, fun f hf ↦ by rw [map_inv, hs f hf]⟩
  | mul u v hu hv =>
    obtain ⟨s, hs⟩ := hu
    obtain ⟨t, ht⟩ := hv
    exact ⟨s ∪ t, fun f h ↦ by rw [map_mul, hs f (fun i hi ↦ h i (Finset.mem_union_left _ hi)),
      ht f (fun i hi ↦ h i (Finset.mem_union_right _ hi))]⟩

/-- **Eventual freeness of distinct generator sequences.** Let a family of sequences in free
 groups be indexed by a set of letters. If each sequence is a basis element on a filter-large
set and every two distinct sequences differ on a filter-large set, then every nonidentity word
in the family evaluates nontrivially on a filter-large set.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(§2, p. 389)][hollandMeklerShelah1985]. -/
public theorem eventually_lift_ne_one {I N : Type*} {K : N → Type*} {l : Filter N}
    (v : I → (n : N) → FreeGroup (K n))
    (hg : ∀ i, ∀ᶠ n in l, v i n ∈ Set.range FreeGroup.of)
    (hs : ∀ i j, i ≠ j → ∀ᶠ n in l, v i n ≠ v j n) (w : FreeGroup I) (hw : w ≠ 1) :
    ∀ᶠ n in l, FreeGroup.lift (fun i ↦ v i n) w ≠ 1 := by
  classical
  obtain ⟨s, hfix⟩ := exists_fixing_support w
  have pairs (i j : I) : ∀ᶠ n in l, v i n = v j n → i = j := by
    by_cases h : i = j
    · exact Eventually.of_forall fun _ _ ↦ h
    · exact (hs i j h).mono fun _ hne he ↦ (hne he).elim
  have hi : ∀ᶠ n in l, ∀ i ∈ s, ∀ j ∈ s, v i n = v j n → i = j :=
    (s.eventually_all).mpr fun i _ ↦ (s.eventually_all).mpr fun j _ ↦ pairs i j
  filter_upwards [(s.eventually_all).mpr (fun i _ ↦ hg i), hi] with n hletter hinj
  let back (k : K n) := if h : ∃ i ∈ s, v i n = FreeGroup.of k then FreeGroup.of h.choose else 1
  let f := (FreeGroup.lift back).comp (FreeGroup.lift fun i ↦ v i n)
  have hgen (i : I) (hi : i ∈ s) : f (FreeGroup.of i) = FreeGroup.of i := by
    obtain ⟨k, hk⟩ := hletter i hi
    have h : ∃ j ∈ s, v j n = FreeGroup.of k := ⟨i, hi, hk.symm⟩
    have he := hinj h.choose h.choose_spec.1 i hi (h.choose_spec.2.trans hk)
    simp [f, ← hk, back, h, he]
  intro he
  apply hw
  rw [← hfix f hgen, MonoidHom.comp_apply, he, map_one]

private def prefixLetter (r : ℕ → Fin 2) (n : ℕ) : Fin (n + 1) :=
  Fin.castLE (Nat.pow_log_le_self 2 (Nat.succ_ne_zero n))
    (finFunctionFinEquiv (fun k : Fin (Nat.log 2 (n + 1)) ↦ r k.val))

private theorem eventually_prefixLetter_ne {r s : ℕ → Fin 2} (hrs : r ≠ s) :
    ∀ᶠ n in atTop, prefixLetter r n ≠ prefixLetter s n := by
  obtain ⟨k, hk⟩ := Function.ne_iff.mp hrs
  filter_upwards [eventually_ge_atTop (2 ^ (k + 1))] with n hn he
  have hlen : k + 1 ≤ Nat.log 2 (n + 1) :=
    (Nat.le_log_iff_pow_le (by decide : 1 < 2) n.succ_ne_zero).mpr (hn.trans n.le_succ)
  have h := finFunctionFinEquiv.injective (Fin.castLE_injective _ he)
  exact hk (congrFun h ⟨k, hlen⟩)

/-- **Independent binary streams in each finite cylinder.** In the product of the free groups
of ranks $1,2,3,\ldots$, prescribe any finite initial segment. There is a family indexed by
binary streams extending the segment, consisting eventually of basis elements, in which each
nonidentity free word is nontrivial at every sufficiently large coordinate.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(§2, p. 389)][hollandMeklerShelah1985]. -/
public theorem exists_independent_in_cylinder (m : ℕ) (p : ∀ n, FreeGroup (Fin (n + 1))) :
    ∃ v : (ℕ → Fin 2) → (n : ℕ) → FreeGroup (Fin (n + 1)),
      (∀ r n, n < m → v r n = p n) ∧ (∀ r n, m ≤ n → v r n ∈ Set.range FreeGroup.of) ∧
      ∀ w : FreeGroup (ℕ → Fin 2), w ≠ 1 →
        ∀ᶠ n in atTop, FreeGroup.lift (fun r ↦ v r n) w ≠ 1 := by
  let v (r : ℕ → Fin 2) (n : ℕ) := if n < m then p n else FreeGroup.of (prefixLetter r n)
  have hg (r : ℕ → Fin 2) (n : ℕ) (hn : m ≤ n) : v r n ∈ Set.range FreeGroup.of :=
    ⟨prefixLetter r n, by simp [v, hn.not_gt]⟩
  refine ⟨v, fun r n hn ↦ by simp [v, hn], hg, eventually_lift_ne_one v
    (fun r ↦ (eventually_ge_atTop m).mono (hg r)) ?_⟩
  intro r s hrs
  filter_upwards [eventually_prefixLetter_ne hrs, eventually_ge_atTop m] with n hne hn
  simpa [v, hn.not_gt, FreeGroup.of_injective.eq_iff] using hne

/-- **A free family with a countable dense subfamily.** The countable product of free groups of
ranks $1,2,3,\ldots$ contains a free family indexed by binary streams. Countably many members of
this same family meet every finite-prefix cylinder. Each family member is a basis element at all
sufficiently large coordinates, and every nontrivial word remains nontrivial eventually.

Source: [W. C. Holland, A. H. Mekler and S. Shelah, *Lawless Order*
(§2, p. 389, initialization of the construction)][hollandMeklerShelah1985]. -/
public theorem exists_independent_dense_family :
    ∃ (v : (ℕ → Fin 2) → (n : ℕ) → FreeGroup (Fin (n + 1))) (d : ℕ → ℕ → Fin 2),
      (∀ (m : ℕ) (p : (j : Fin m) → FreeGroup (Fin (j.val + 1))),
        ∃ k, ∀ j : Fin m, v (d k) j.val = p j) ∧
      (∀ r, ∀ᶠ n in atTop, v r n ∈ Set.range FreeGroup.of) ∧
      (∀ r s, r ≠ s → ∀ᶠ n in atTop, v r n ≠ v s n) ∧
      ∀ w : FreeGroup (ℕ → Fin 2), w ≠ 1 →
        ∀ᶠ n in atTop, FreeGroup.lift (fun r ↦ v r n) w ≠ 1 := by
  classical
  let Stem := (m : ℕ) × ((j : Fin m) → FreeGroup (Fin (j.val + 1)))
  have hinh : Nonempty Stem := ⟨⟨0, fun _ ↦ 1⟩⟩
  have hct : Countable Stem := inferInstanceAs (Countable (Sigma _))
  obtain ⟨p, hp⟩ := countable_iff_exists_surjective.mp hct
  let d (k j : ℕ) : Fin 2 := if k = j then 1 else 0
  have hd : Function.Injective d := by
    intro k j he
    by_contra hn
    simpa [d, Ne.symm hn] using congrFun he k
  let stem (r : ℕ → Fin 2) := p (Function.invFun d r)
  let v (r : ℕ → Fin 2) (n : ℕ) := if h : n < (stem r).1 then (stem r).2 ⟨n, h⟩
    else FreeGroup.of (prefixLetter r n)
  have tail (r : ℕ → Fin 2) : ∀ᶠ n in atTop, v r n = FreeGroup.of (prefixLetter r n) :=
    (eventually_ge_atTop (stem r).1).mono fun n hn ↦ by simp [v, hn.not_gt]
  have hg (r : ℕ → Fin 2) : ∀ᶠ n in atTop, v r n ∈ Set.range FreeGroup.of :=
    (tail r).mono fun n hn ↦ ⟨prefixLetter r n, hn.symm⟩
  have sep (r s : ℕ → Fin 2) (hrs : r ≠ s) : ∀ᶠ n in atTop, v r n ≠ v s n := by
    filter_upwards [tail r, tail s, eventually_prefixLetter_ne hrs] with n hr hs hne
    rw [hr, hs]; exact FreeGroup.of_injective.ne hne
  refine ⟨v, d, ?_, hg, sep, eventually_lift_ne_one v hg sep⟩
  intro m b
  obtain ⟨k, hk⟩ := hp (⟨m, b⟩ : Stem)
  have he : stem (d k) = ⟨m, b⟩ := by simpa only [stem, Function.leftInverse_invFun hd k] using hk
  refine ⟨k, fun j ↦ ?_⟩
  let val (s : Stem) := if h : j.val < s.1 then s.2 ⟨j.val, h⟩
    else FreeGroup.of (prefixLetter (d k) j.val)
  exact (congrArg val he).trans (by simp [val])

end MathlibExt.GroupTheory.IndependentSequences
