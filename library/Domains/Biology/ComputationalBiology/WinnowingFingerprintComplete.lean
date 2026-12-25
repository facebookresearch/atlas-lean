/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Bioinformatics.Assembly.DeBruijn
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Perm
public import Mathlib.SetTheory.Cardinal.Finite
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Topology.Algebra.Ring.Real
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Winnowing: density of local fingerprinting algorithms

Schleimer, Wilkerson and Aiken (2003): a document is hashed into the sequence `h_1, …, h_n` of the
hashes of its `k`-grams; with guarantee threshold `t` the window size is `w = t - k + 1`, and every
window of `w` consecutive hashes must contribute a selected hash. A fingerprinting algorithm is
local (Definition 2) with selection function `S`, which maps a `w`-tuple of hashes to an offset in
`{0, …, w - 1}`, if for every window `h_i, …, h_{i+w-1}` the hash at position `i + S(window)` is
selected; other positions of the input may be selected too. Winnowing (Definition 1) selects the
minimum hash of each window, the rightmost one on ties, and saves exactly the selected positions.

* Lemma 1: any matching pair of substrings of length at least `t` is found by any local algorithm.
* Section 3.1: for independent uniformly distributed hashes, ignoring ties (the source assumes
  "the space of hash values is very large so that we can safely ignore the possibility that there
  is a tie"), the density of winnowing (the expected proportion of selected hashes) is
  `2 / (w + 1)`: a window other than the first is charged (is the first window selecting its
  minimum) with probability `2 / (w + 1)`.
* Theorem 1: any local algorithm with noise threshold `k` and guarantee `t = w + k - 1` has density
  at least `1.5 / (w + 1)` for independent uniformly distributed hashes.

Positions and windows are `0`-based here (the source numbers windows from `1`). The no-ties model
is formalized exactly: the hashes are i.i.d. uniform on a finite linear order `H` conditioned on
all `n` values being distinct, which needs `n ≤ |H|`; the same counts hold for a uniformly random
permutation of the positions. The density limit `n → ∞` is stated for uniform permutations as
the source's no-ties idealization: for a fixed finite `H` with ties allowed, the limit can differ
from `2 / (w + 1)` (for `w = 2` and `|H| = 2` it is `3 / 4`). Theorem 1 allows ties: the hashes
are uniform on all of `Fin n → H` for a finite nonempty `H`, and density is the limit inferior of
`E[#selected] / n`.

Sources: S. Schleimer, D. S. Wilkerson and A. Aiken, "Winnowing: local algorithms for document
fingerprinting", Proceedings of the 2003 ACM SIGMOD International Conference on Management of Data,
76–85, doi:10.1145/872757.872770, Definitions 1–2, Section 3.1, Lemma 1 and Theorem 1.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.WinnowingFingerprintWanted

open Filter Topology
open Cslib.Bioinformatics.Assembly.DeBruijn (kmers)

variable {H : Type*} [LinearOrder H]

/-- The window of `w` hashes starting at position `i` (`i + w ≤ n`), as a `w`-tuple. -/
def window {n : ℕ} (w : ℕ) (h : Fin n → H) (i : ℕ) (hi : i + w ≤ n) : Fin w → H :=
  fun j => h ⟨i + j, by omega⟩

/-- The offset of the **rightmost minimum** of a `w`-tuple (`0` for `w = 0`). -/
noncomputable def rightmostArgmin {w : ℕ} (x : Fin w → H) : ℕ :=
  ((Finset.univ.filter fun j : Fin w => ∀ j', x j ≤ x j').image Fin.val).sup id

/-- The positions selected by the local algorithm with selection function `S`: `i + S(window i)`
for every window `i` with `i + w ≤ n`. -/
noncomputable def localSel {n w : ℕ} (S : (Fin w → H) → Fin w) (h : Fin n → H) :
    Finset ℕ :=
  (Finset.range (n + 1 - w)).attach.image fun i =>
    if hi : i.1 + w ≤ n then i.1 + S (window w h i.1 hi) else 0

/-- **Winnowing** (Definition 1): the positions of the rightmost minimum of every window of size
`w ≥ 1`, all of them positions of the input; no position for `w = 0`, which has no windows. -/
noncomputable def winnow {n : ℕ} (w : ℕ) (h : Fin n → H) : Finset ℕ :=
  if w = 0 then ∅ else
    (Finset.range (n + 1 - w)).attach.image fun i =>
      if hi : i.1 + w ≤ n then i.1 + rightmostArgmin (window w h i.1 hi) else 0

/-- **Charged window.** Window `i` of winnowing, of size `w ≥ 1`, is charged when it selects a
position that no window to its left selects (`C(p)` is the leftmost window selecting `p`); no
window is charged for `w = 0`. -/
def Charged {n : ℕ} (w : ℕ) (h : Fin n → H) (i : ℕ) : Prop :=
  0 < w ∧ ∃ hi : i + w ≤ n, ∀ i' (hi' : i' + w ≤ n), i' < i →
    i' + rightmostArgmin (window w h i' hi') ≠ i + rightmostArgmin (window w h i hi)

/-- **Local algorithm** (Definition 2). The output map `F` is local with selection function `S`
when, on every input `h` of every length `n`, it selects at least the positions `i + S(window i)`
and only positions of the input (`F n h ⊆ {0, …, n - 1}`). -/
def IsLocal {w : ℕ} (S : (Fin w → H) → Fin w)
    (F : ∀ n, (Fin n → H) → Finset ℕ) : Prop :=
  ∀ n (h : Fin n → H), localSel S h ⊆ F n h ∧ F n h ⊆ Finset.range n

/-- The hashes of the `k`-grams of a document `u`: at `i`, `g` applied to entry `i` of
`Cslib.Bioinformatics.Assembly.DeBruijn.kmers k u`, the `k`-gram `(u.drop i).take k` starting at
position `i ≤ |u| - k` (the `range` and `map` in `kmers` give it length `|u| + 1 - k`). -/
def kgramHashes {α : Type*} (k : ℕ) (g : List α → H) (u : List α) :
    Fin (u.length + 1 - k) → H :=
  fun i => g ((kmers k u)[i.1]'(by
    simpa only [kmers, List.length_map, List.length_range] using i.2))

/-! ### Helper lemmas for Lemma 1 (`exists_selected_of_shared_substring`) -/

omit [LinearOrder H] in
private lemma mem_localSel_of_le {n w : ℕ} (S : (Fin w → H) → Fin w) (h : Fin n → H)
    (i : ℕ) (hi : i + w ≤ n) (_hw : 1 ≤ w) :
    i + (S (window w h i hi)).1 ∈ localSel S h := by
  unfold localSel
  refine Finset.mem_image.mpr
    ⟨⟨i, Finset.mem_range.mpr (by omega)⟩, Finset.mem_attach _ _, ?_⟩
  simp [hi]

omit [LinearOrder H] in
private lemma kgramHashes_apply {α : Type*} (k : ℕ) (g : List α → H) (u : List α)
    (i : Fin (u.length + 1 - k)) :
    kgramHashes k g u i = g ((u.drop i.1).take k) := by
  simp [kgramHashes, kmers]

private lemma drop_take_of_shared {α : Type*} {u v : List α} {p q L r k : ℕ}
    (hshared : (u.drop p).take L = (v.drop q).take L) (hrk : r + k ≤ L) :
    (u.drop (p + r)).take k = (v.drop (q + r)).take k := by
  have h1 : ∀ (xs : List α) (a : ℕ),
      (((xs.drop a).take L).drop r).take k = (xs.drop (a + r)).take k := fun xs a => by
    rw [List.drop_take, List.drop_drop, List.take_take, min_eq_left (by omega)]
  rw [← h1 u p, ← h1 v q, hshared]

set_option linter.unusedSectionVars false in
/-- **Local algorithms find every long match** (Schleimer, Wilkerson and Aiken 2003, Lemma 1): for
`k ≥ 1`, `w ≥ 1`, guarantee `t = w + k - 1`, any hash `g` of `k`-grams, any selection function
`S` and any local algorithm `F` with selection function `S`: if documents `u` and `v` share a
substring of length `L ≥ t`, at offset `p` in `u` and `q` in `v`, then some `j ≤ L - k` gives
selected `k`-gram positions `p + j` in `u` and `q + j` in `v`, both of which hash the same
`k`-gram of the shared substring.

Source: Schleimer, Wilkerson and Aiken (2003), Lemma 1. -/
public theorem exists_selected_of_shared_substring {α : Type*} (k w : ℕ) (hk : 1 ≤ k)
    (hw : 1 ≤ w) (g : List α → H) (S : (Fin w → H) → Fin w)
    (F : ∀ n, (Fin n → H) → Finset ℕ) (hF : IsLocal S F) (u v : List α) (p q L : ℕ)
    (hL : w + k - 1 ≤ L) (hpu : p + L ≤ u.length) (hqv : q + L ≤ v.length)
    (hshared : (u.drop p).take L = (v.drop q).take L) :
    ∃ j, j + k ≤ L ∧ p + j ∈ F _ (kgramHashes k g u) ∧
      q + j ∈ F _ (kgramHashes k g v) := by
  have hp : p + w ≤ u.length + 1 - k := by omega
  have hq : q + w ≤ v.length + 1 - k := by omega
  have hwin : window w (kgramHashes k g u) p hp = window w (kgramHashes k g v) q hq := by
    ext r
    simp only [window, kgramHashes_apply]
    exact congrArg g (drop_take_of_shared hshared (by omega))
  set j : Fin w := S (window w (kgramHashes k g u) p hp)
  refine ⟨j.1, by omega, ?_, ?_⟩
  · exact (hF _ (kgramHashes k g u)).1 (mem_localSel_of_le S _ p hp hw)
  · have hmem := mem_localSel_of_le S (kgramHashes k g v) q hq hw
    rw [← hwin] at hmem
    exact (hF _ (kgramHashes k g v)).1 hmem

/-! ### Helper lemmas for `rightmostArgmin`, `Charged`, and `winnow` -/

private lemma rightmostArgmin_spec {w : ℕ} (hw : 1 ≤ w) (x : Fin w → H) :
    ∃ j : Fin w, rightmostArgmin x = j.1 ∧ (∀ j' : Fin w, x j ≤ x j') ∧
      (∀ j' : Fin w, (∀ j'' : Fin w, x j' ≤ x j'') → j'.1 ≤ j.1) := by
  have : Nonempty (Fin w) := ⟨⟨0, hw⟩⟩
  let S : Finset (Fin w) := Finset.univ.filter fun j : Fin w => ∀ j', x j ≤ x j'
  have hSne : S.Nonempty := by
    obtain ⟨m, _, hm⟩ := Finset.exists_min_image Finset.univ x Finset.univ_nonempty
    exact ⟨m, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun j' => hm j' (Finset.mem_univ _)⟩⟩
  have hIne : (S.image Fin.val).Nonempty := hSne.image _
  obtain ⟨v, hv_mem, hv_eq⟩ := Finset.exists_mem_eq_sup (S.image Fin.val) hIne id
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hv_mem
  have hj_min : ∀ j' : Fin w, x j ≤ x j' := (Finset.mem_filter.mp hj_mem).2
  refine ⟨j, hv_eq, hj_min, fun j' hj' => ?_⟩
  have hj'_mem : j'.1 ∈ S.image Fin.val :=
    Finset.mem_image.mpr ⟨j', Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj'⟩, rfl⟩
  have hle := Finset.le_sup (f := id) hj'_mem
  simpa only [id_eq, hv_eq] using hle

private lemma rightmostArgmin_lt {w : ℕ} (hw : 1 ≤ w) (x : Fin w → H) :
    rightmostArgmin x < w := by
  obtain ⟨j, hj, _, _⟩ := rightmostArgmin_spec hw x
  rw [hj]; exact j.2

private lemma rightmostArgmin_eq_of_injective {w : ℕ} (hw : 1 ≤ w) {x : Fin w → H}
    (hx : Function.Injective x) (j : Fin w) :
    rightmostArgmin x = j.1 ↔ ∀ j' : Fin w, x j ≤ x j' := by
  obtain ⟨m, hm_eq, hm_min, _⟩ := rightmostArgmin_spec hw x
  constructor
  · intro h
    have hmj : m = j := Fin.ext (hm_eq.symm.trans h)
    rwa [← hmj]
  · intro hj_min
    have hmj : m = j := hx (le_antisymm (hm_min j) (hj_min m))
    rw [hm_eq, hmj]

/-- For an injective sequence `h : Fin n → H` and a window `i ≥ 1` with `i + w ≤ n`,
window `i` is charged iff the minimum of `h` on `{i - 1, …, i + w - 1}` occurs at `i - 1` or
`i + w - 1`. -/
private lemma charged_iff_endpoint_min {n w i : ℕ} (hw : 1 ≤ w) (hi₁ : 1 ≤ i)
    (hi : i + w ≤ n) {h : Fin n → H} (hinj : Function.Injective h) :
    Charged w h i ↔
      (∀ r : Fin (w + 1), h ⟨i - 1, by omega⟩ ≤ h ⟨i - 1 + r.1, by omega⟩) ∨
      (∀ r : Fin (w + 1), h ⟨i + w - 1, by omega⟩ ≤ h ⟨i - 1 + r.1, by omega⟩) := by
  have hwin_inj : ∀ j (hj : j + w ≤ n), Function.Injective (window w h j hj) :=
    fun j hj a b hab => by
      have := hinj hab
      exact Fin.ext (by simpa [Fin.mk.injEq] using this)
  obtain ⟨mi, hmi_eq, hmi_min, _⟩ := rightmostArgmin_spec hw (window w h i hi)
  constructor
  · intro ⟨_, _, hch⟩
    by_contra hnot
    push Not at hnot
    obtain ⟨⟨r₁, hr₁⟩, ⟨r₂, hr₂⟩⟩ := hnot
    obtain ⟨m, _, hm_min⟩ := Finset.exists_min_image Finset.univ
      (fun r : Fin (w + 1) => h ⟨i - 1 + r.1, by omega⟩)
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    have hm0 : m.1 ≠ 0 := by
      intro h0
      have : h ⟨i - 1, by omega⟩ ≤ h ⟨i - 1 + r₁.1, by omega⟩ := by
        have hle := hm_min r₁ (Finset.mem_univ _)
        simpa [h0] using hle
      exact not_lt.mpr this hr₁
    have hmw : m.1 ≠ w := by
      intro hw'
      have : h ⟨i + w - 1, by omega⟩ ≤ h ⟨i - 1 + r₂.1, by omega⟩ := by
        have hle := hm_min r₂ (Finset.mem_univ _)
        have hidx : (⟨i - 1 + m.1, by omega⟩ : Fin n) = ⟨i + w - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        rwa [hidx] at hle
      exact not_lt.mpr this hr₂
    have hi_prev : (i - 1) + w ≤ n := by omega
    have hprev_eq : rightmostArgmin (window w h (i - 1) hi_prev) = m.1 := by
      refine (rightmostArgmin_eq_of_injective hw (hwin_inj _ hi_prev) ⟨m.1, by omega⟩).mpr
        fun j' => ?_
      exact hm_min ⟨j'.1, by omega⟩ (Finset.mem_univ _)
    have hcurr_eq : rightmostArgmin (window w h i hi) = m.1 - 1 := by
      refine (rightmostArgmin_eq_of_injective hw (hwin_inj _ hi) ⟨m.1 - 1, by omega⟩).mpr
        fun j' => ?_
      have h1 : (⟨i + (m.1 - 1), by omega⟩ : Fin n) = ⟨i - 1 + m.1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have h2 : (⟨i + j'.1, by omega⟩ : Fin n) = ⟨i - 1 + (j'.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      simp only [window, h1, h2]
      exact hm_min ⟨j'.1 + 1, by omega⟩ (Finset.mem_univ _)
    have hne := hch (i - 1) hi_prev (by omega)
    rw [hprev_eq, hcurr_eq] at hne
    omega
  · intro hdisj
    refine ⟨by omega, hi, fun i' hi' hlt heq => ?_⟩
    obtain ⟨mi', hmi'_eq, hmi'_min, _⟩ := rightmostArgmin_spec hw (window w h i' hi')
    rw [hmi_eq, hmi'_eq] at heq
    rcases hdisj with hleft | hright
    · have hmem_prev : i - 1 - i' < w := by omega
      have hle1 : h ⟨i' + mi'.1, by omega⟩ ≤ h ⟨i' + (i - 1 - i'), by omega⟩ :=
        hmi'_min ⟨i - 1 - i', hmem_prev⟩
      have hidx1 : (⟨i' + (i - 1 - i'), by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ :=
        Fin.ext (by dsimp; omega)
      have hidx2 : (⟨i' + mi'.1, by omega⟩ : Fin n) = ⟨i - 1 + (mi.1 + 1), by omega⟩ :=
        Fin.ext (by dsimp; omega)
      rw [hidx1, hidx2] at hle1
      have hle2 := hleft ⟨mi.1 + 1, by omega⟩
      have hfin := hinj (le_antisymm hle1 hle2)
      have hval := congrArg Fin.val hfin
      dsimp at hval
      omega
    · have hmi_eq_w : rightmostArgmin (window w h i hi) = w - 1 := by
        refine (rightmostArgmin_eq_of_injective hw (hwin_inj _ hi) ⟨w - 1, by omega⟩).mpr
          fun j' => ?_
        have h1 : (⟨i + (w - 1), by omega⟩ : Fin n) = ⟨i + w - 1, by omega⟩ :=
          Fin.ext (by dsimp; omega)
        have h2 : (⟨i + j'.1, by omega⟩ : Fin n) = ⟨i - 1 + (j'.1 + 1), by omega⟩ :=
          Fin.ext (by dsimp; omega)
        simp only [window, h1, h2]
        exact hright ⟨j'.1 + 1, by omega⟩
      have : mi.1 = w - 1 := by omega
      omega

/-- **Charging probability under uniform permutations** (Schleimer, Wilkerson and Aiken 2003,
Section 3.1, the no-ties model): for `w ≥ 1` and a window `i` with `1 ≤ i` and `i + w ≤ n`,
among all permutations `σ` of the `n` positions, used as hashes, exactly the fraction
`2 / (w + 1)` charge window `i`: `#{σ | window i charged} · (w + 1) = 2 · n!`.

Source: Schleimer, Wilkerson and Aiken (2003), Section 3.1. -/
public theorem card_charged_perm (n w i : ℕ) (hw : 1 ≤ w) (hi₁ : 1 ≤ i) (hi : i + w ≤ n) :
    Nat.card {σ : Equiv.Perm (Fin n) // Charged w (fun x => σ x) i} * (w + 1) =
      2 * n.factorial := by
  classical
  -- Define the `(w + 1)`-element block `b r = ⟨i - 1 + r, _⟩`.
  let b : Fin (w + 1) → Fin n := fun r => ⟨i - 1 + r.1, by omega⟩
  have hb_inj : Function.Injective b := fun r₁ r₂ h =>
    Fin.ext (by have := congrArg Fin.val h; dsimp [b] at this; omega)
  let isMin : Equiv.Perm (Fin n) → Fin (w + 1) → Prop :=
    fun σ r => ∀ r' : Fin (w + 1), σ (b r) ≤ σ (b r')
  -- For each `r : Fin (w + 1)`, let `F r = {σ | isMin σ r}`.
  let F : Fin (w + 1) → Finset (Equiv.Perm (Fin n)) :=
    fun r => Finset.univ.filter fun σ => isMin σ r
  -- All fibers `F r` have the same cardinality via `Equiv.swap (b 0) (b r)`.
  have hF_card : ∀ r : Fin (w + 1), (F r).card = (F ⟨0, by omega⟩).card := by
    intro r
    let e : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
      Equiv.mulRight (Equiv.swap (b ⟨0, by omega⟩) (b r))
    refine Finset.card_bij (fun σ _ => e σ) ?_ ?_ ?_
    · intro σ hσ
      have hmin : isMin σ r := (Finset.mem_filter.mp hσ).2
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r' => ?_⟩
      change σ (Equiv.swap (b ⟨0, by omega⟩) (b r) (b ⟨0, by omega⟩)) ≤
        σ (Equiv.swap (b ⟨0, by omega⟩) (b r) (b r'))
      rw [Equiv.swap_apply_left]
      by_cases h1 : r' = ⟨0, by omega⟩
      · subst h1; rw [Equiv.swap_apply_left]
      · by_cases h2 : r' = r
        · subst h2; rw [Equiv.swap_apply_right]; exact hmin ⟨0, by omega⟩
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (hb_inj h)) (fun h => h2 (hb_inj h))]
          exact hmin r'
    · intro σ₁ _ σ₂ _ h; exact e.injective h
    · intro τ hτ
      have hmin : isMin τ ⟨0, by omega⟩ := (Finset.mem_filter.mp hτ).2
      refine ⟨e.symm τ, Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r' => ?_⟩,
        e.apply_symm_apply τ⟩
      have hsymm : ∀ x, e.symm τ x = τ (Equiv.swap (b ⟨0, by omega⟩) (b r) x) := fun x => by
        change (τ * (Equiv.swap (b ⟨0, by omega⟩) (b r))⁻¹) x = _
        rw [Equiv.swap_inv]; rfl
      rw [hsymm, hsymm, Equiv.swap_apply_right]
      by_cases h1 : r' = ⟨0, by omega⟩
      · subst h1; rw [Equiv.swap_apply_left]; exact hmin r
      · by_cases h2 : r' = r
        · subst h2; rw [Equiv.swap_apply_right]
        · rw [Equiv.swap_apply_of_ne_of_ne (fun h => h1 (hb_inj h)) (fun h => h2 (hb_inj h))]
          exact hmin r'
  -- The fibers `F r` partition `Equiv.Perm (Fin n)`.
  have hF_disj : Set.PairwiseDisjoint (Finset.univ : Finset (Fin (w + 1))) F := by
    intro r₁ _ r₂ _ hne
    dsimp [Function.onFun]
    rw [Finset.disjoint_left]
    intro σ h₁ h₂
    have hm₁ := (Finset.mem_filter.mp h₁).2 r₂
    have hm₂ := (Finset.mem_filter.mp h₂).2 r₁
    exact hne (hb_inj (σ.injective (le_antisymm hm₁ hm₂)))
  have hF_union : (Finset.univ : Finset (Fin (w + 1))).biUnion F = Finset.univ := by
    ext σ
    simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
    obtain ⟨r, _, hr⟩ := Finset.exists_min_image Finset.univ (fun r => σ (b r))
      ⟨⟨0, by omega⟩, Finset.mem_univ _⟩
    exact ⟨r, Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun r' => hr r' (Finset.mem_univ _)⟩⟩
  have hsum_F : (w + 1) * (F ⟨0, by omega⟩).card = n.factorial := by
    have h1 := Finset.card_biUnion hF_disj
    rw [hF_union, Finset.card_univ, Fintype.card_perm, Fintype.card_fin] at h1
    rw [h1]
    simp only [hF_card, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  -- Charged permutations are `F 0 ∪ F w` (disjoint since `1 ≤ w`).
  have hch_eq : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      Charged w (fun x => σ x) i) = F ⟨0, by omega⟩ ∪ F ⟨w, by omega⟩ := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, F, isMin, b]
    have h := charged_iff_endpoint_min hw hi₁ hi σ.injective
    have h0 : (⟨i - 1 + 0, by omega⟩ : Fin n) = ⟨i - 1, by omega⟩ := Fin.ext rfl
    have hw' : (⟨i - 1 + w, by omega⟩ : Fin n) = ⟨i + w - 1, by omega⟩ :=
      Fin.ext (by dsimp; omega)
    simpa only [h0, hw'] using h
  have hdisj0w : Disjoint (F ⟨0, by omega⟩) (F ⟨w, by omega⟩) :=
    hF_disj (Finset.mem_univ _) (Finset.mem_univ _) (fun h => by
      have := congrArg Fin.val h; dsimp at this; omega)
  have hcard_ch : Nat.card {σ : Equiv.Perm (Fin n) // Charged w (fun x => σ x) i} =
      2 * (F ⟨0, by omega⟩).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hch_eq,
      Finset.card_union_of_disjoint hdisj0w, hF_card ⟨w, by omega⟩]
    ring
  rw [hcard_ch]
  calc
    2 * (F ⟨0, by omega⟩).card * (w + 1) = 2 * ((w + 1) * (F ⟨0, by omega⟩).card) := by ring
    _ = 2 * n.factorial := by rw [hsum_F]

/-! ### Helper lemmas for `sum_card_winnow_perm` and `sum_card_winnow_injective` -/

open Classical in
/-- For any hash sequence `h : Fin n → H` and `w ≥ 1`, `#(winnow w h)` equals the number of
charged windows `i < n + 1 - w`. -/
private lemma card_winnow_eq_card_charged {n w : ℕ} (hw : 1 ≤ w) (h : Fin n → H) :
    (winnow w h).card =
      ((Finset.range (n + 1 - w)).filter fun i => Charged w h i).card := by
  have hw0 : w ≠ 0 := by omega
  have hex_of_mem : ∀ p ∈ winnow w h, ∃ i, i < n + 1 - w ∧ ∃ hi : i + w ≤ n,
      i + rightmostArgmin (window w h i hi) = p := by
    intro p hp
    unfold winnow at hp
    rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hw0)] at hp
    obtain ⟨⟨i, hi_mem⟩, _, hpi⟩ := Finset.mem_image.mp hp
    have hi_lt : i < n + 1 - w := Finset.mem_range.mp hi_mem
    have hi_le : i + w ≤ n := by omega
    simp only [hi_le, ↓reduceDIte] at hpi
    exact ⟨i, hi_lt, hi_le, hpi⟩
  refine Finset.card_bij (fun p (hp : p ∈ winnow w h) => Nat.find (hex_of_mem p hp)) ?_ ?_ ?_
  · intro p hp
    have hspec := Nat.find_spec (hex_of_mem p hp)
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hspec.1, by omega, hspec.2.1, ?_⟩
    intro i' hi' hlt heq
    have hmin := Nat.find_min (hex_of_mem p hp) hlt
    exact hmin ⟨by omega, hi', heq.trans hspec.2.2⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    obtain ⟨_, hi₁, h₁⟩ := Nat.find_spec (hex_of_mem p₁ hp₁)
    obtain ⟨_, hi₂, h₂⟩ := Nat.find_spec (hex_of_mem p₂ hp₂)
    generalize Nat.find (hex_of_mem p₁ hp₁) = i₁ at hi₁ h₁ heq
    generalize Nat.find (hex_of_mem p₂ hp₂) = i₂ at hi₂ h₂ heq
    subst heq
    exact h₁.symm.trans h₂
  · intro i hi_mem
    obtain ⟨hi_rng, _, hi_le, hch⟩ := Finset.mem_filter.mp hi_mem
    have hi_lt := Finset.mem_range.mp hi_rng
    set p := i + rightmostArgmin (window w h i hi_le)
    have hp_mem : p ∈ winnow w h := by
      unfold winnow; rw [ite_eq_right_iff.mpr (fun h0 => absurd h0 hw0)]
      refine Finset.mem_image.mpr ⟨⟨i, hi_rng⟩, Finset.mem_attach _ _, ?_⟩
      simp only [hi_le, ↓reduceDIte]; rfl
    refine ⟨p, hp_mem, ?_⟩
    have hle : Nat.find (hex_of_mem p hp_mem) ≤ i :=
      Nat.find_min' (hex_of_mem p hp_mem) ⟨hi_lt, hi_le, rfl⟩
    have hge : i ≤ Nat.find (hex_of_mem p hp_mem) := by
      by_contra hlt
      push Not at hlt
      have hs := Nat.find_spec (hex_of_mem p hp_mem)
      exact hch (Nat.find (hex_of_mem p hp_mem)) hs.2.1 hlt hs.2.2
    omega

/-- **Expected number of winnowing fingerprints, uniform permutations**, a finite-length
consequence of Schleimer, Wilkerson and Aiken (2003), Section 3.1, which gives the charging
probability and the density but not this boundary-corrected count: for `n ≥ w ≥ 1`, the average
over all permutations `σ` of the `n` positions of `#winnow σ` is `1 + 2 (n - w) / (w + 1)`,
exactly one at `n = w`:
`(∑_σ #winnow σ) · (w + 1) = n! · ((w + 1) + 2 (n - w))`.

Source: a finite-length consequence of Schleimer, Wilkerson and Aiken (2003), Section 3.1. -/
public theorem sum_card_winnow_perm (n w : ℕ) (hw : 1 ≤ w) (hn : w ≤ n) :
    (∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card) * (w + 1) =
      n.factorial * ((w + 1) + 2 * (n - w)) := by
  classical
  have hstep1 : (∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card) =
      ∑ i ∈ Finset.range (n + 1 - w),
        (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => Charged w (fun x => σ x) i).card := by
    simp_rw [card_winnow_eq_card_charged hw, Finset.card_filter]
    rw [Finset.sum_comm]
  rw [hstep1, Finset.sum_mul]
  have hsplit : n + 1 - w = (n - w) + 1 := by omega
  rw [hsplit, Finset.sum_range_succ']
  have h0 : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
      Charged w (fun x => σ x) 0).card * (w + 1) = n.factorial * (w + 1) := by
    have hall : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        Charged w (fun x => σ x) 0) = Finset.univ := by
      ext σ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact ⟨by omega, by omega, fun i' _ hlt => by omega⟩
    rw [hall, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hpos : ∀ k ∈ Finset.range (n - w),
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) =>
        Charged w (fun x => σ x) (k + 1)).card * (w + 1) = 2 * n.factorial := by
    intro k hk
    have hk_lt := Finset.mem_range.mp hk
    have hc := card_charged_perm n w (k + 1) hw (by omega) (by omega)
    rwa [Nat.card_eq_fintype_card, Fintype.card_subtype] at hc
  rw [h0, Finset.sum_congr rfl hpos, Finset.sum_const, Finset.card_range, smul_eq_mul]
  ring

private lemma rightmostArgmin_comp_strictMono {H' : Type*} [LinearOrder H'] {w : ℕ}
    (x : Fin w → H) {f : H → H'} (hf : StrictMono f) :
    rightmostArgmin (f ∘ x) = rightmostArgmin x := by
  unfold rightmostArgmin
  congr 2
  ext j
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply]
  exact forall_congr' fun j' => hf.le_iff_le

private lemma winnow_comp_strictMono {H' : Type*} [LinearOrder H'] {n w : ℕ}
    (h : Fin n → H) {f : H → H'} (hf : StrictMono f) :
    winnow w (f ∘ h) = winnow w h := by
  unfold winnow
  split_ifs with hw0
  · rfl
  · congr 1
    ext ⟨i, hi_mem⟩
    split_ifs with hi
    · have hwin : window w (f ∘ h) i hi = f ∘ window w h i hi := rfl
      rw [hwin, rightmostArgmin_comp_strictMono _ hf]
    · rfl

/-- **Expected number of winnowing fingerprints, i.i.d. uniform hashes without ties**, a
finite-length consequence of Schleimer, Wilkerson and Aiken (2003), Section 3.1, with the source's
no-ties assumption made exact; the source gives the charging probability and the density but not
this boundary-corrected count: for a finite linear order `H`, `n ≥ w ≥ 1` and `n ≤ |H|` (so
that injective hash sequences exist), the average of `#winnow h` over injective `h : Fin n → H`
(i.i.d. uniform hashes conditioned on being distinct) is `1 + 2 (n - w) / (w + 1)`, exactly one at
`n = w`:
`(∑_{h injective} #winnow h) · (w + 1) = #{h injective} · ((w + 1) + 2 (n - w))`.

Source: a finite-length consequence of Schleimer, Wilkerson and Aiken (2003), Section 3.1. -/
public theorem sum_card_winnow_injective [Fintype H] [DecidableEq H] (n w : ℕ)
    (hw : 1 ≤ w) (hn : w ≤ n) (hH : n ≤ Fintype.card H) :
    (∑ h ∈ Finset.univ.filter (fun h : Fin n → H => Function.Injective h),
        (winnow w h).card) * (w + 1) =
      (Finset.univ.filter fun h : Fin n → H => Function.Injective h).card *
        ((w + 1) + 2 * (n - w)) := by
  have _ := hH
  classical
  -- Partition injective `h : Fin n → H` by their range `S` (a `Finset H` of card `n`).
  let Inj : Finset (Fin n → H) := Finset.univ.filter Function.Injective
  let Subsets : Finset (Finset H) := Finset.univ.powersetCard n
  have hpart : ∀ h ∈ Inj, Finset.univ.image h ∈ Subsets := by
    intro h hh
    have hinj : Function.Injective h := (Finset.mem_filter.mp hh).2
    refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, ?_⟩
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
  -- Each fiber `{h ∈ Inj | image h = S}` is in bijection with `Perm (Fin n)`.
  have hfiber : ∀ S ∈ Subsets,
      (∑ h ∈ Inj.filter (fun h => Finset.univ.image h = S), (winnow w h).card) =
        ∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card ∧
      (Inj.filter (fun h => Finset.univ.image h = S)).card = n.factorial := by
    intro S hS
    have hScard : S.card = n := (Finset.mem_powersetCard.mp hS).2
    let eS : Fin n ≃o S := S.orderIsoOfFin hScard
    let emb : Fin n → H := fun x => (eS x).1
    have hemb_mono : StrictMono emb := fun a b hab => eS.strictMono hab
    have hemb_inj : Function.Injective emb := hemb_mono.injective
    let toH : Equiv.Perm (Fin n) → (Fin n → H) := fun σ x => emb (σ x)
    have htoH_mem : ∀ σ : Equiv.Perm (Fin n),
        toH σ ∈ Inj.filter (fun h => Finset.univ.image h = S) := by
      intro σ
      refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, hemb_inj.comp σ.injective⟩, ?_⟩
      ext y
      simp only [Finset.mem_image, Finset.mem_univ, true_and, toH, emb]
      constructor
      · rintro ⟨x, rfl⟩; exact (eS (σ x)).2
      · intro hy
        exact ⟨σ.symm (eS.symm ⟨y, hy⟩), by simp⟩
    have htoH_inj : ∀ σ₁ (_ : σ₁ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))))
        σ₂ (_ : σ₂ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n)))),
        toH σ₁ = toH σ₂ → σ₁ = σ₂ := by
      intro σ₁ _ σ₂ _ heq
      exact Equiv.ext fun x => hemb_inj (congrFun heq x)
    have htoH_surj : ∀ h ∈ Inj.filter (fun h => Finset.univ.image h = S),
        ∃ σ, ∃ _ : σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), toH σ = h := by
      intro h hh
      obtain ⟨hI, himg⟩ := Finset.mem_filter.mp hh
      have hinj : Function.Injective h := (Finset.mem_filter.mp hI).2
      have hmemS : ∀ x : Fin n, h x ∈ S := fun x => by
        rw [← himg]; exact Finset.mem_image_of_mem h (Finset.mem_univ x)
      let f : Fin n → Fin n := fun x => eS.symm ⟨h x, hmemS x⟩
      have hf_inj : Function.Injective f := fun a b hab => by
        have h1 := congrArg (fun z => (eS z).1) hab
        dsimp only [f] at h1
        simp only [OrderIso.apply_symm_apply] at h1
        exact hinj h1
      let σ : Equiv.Perm (Fin n) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
      refine ⟨σ, Finset.mem_univ _, funext fun x => ?_⟩
      simp [toH, emb, σ, f]
    constructor
    · refine (Finset.sum_bij (fun σ _ => toH σ) (fun σ _ => htoH_mem σ)
        htoH_inj htoH_surj fun σ _ => ?_).symm
      exact (winnow_comp_strictMono (fun x => σ x) hemb_mono).symm ▸ rfl
    · have hperm : (Finset.univ : Finset (Equiv.Perm (Fin n))).card = n.factorial := by
        rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
      rw [← hperm]
      exact (Finset.card_bij (fun σ _ => toH σ) (fun σ _ => htoH_mem σ)
        htoH_inj htoH_surj).symm
  have hsum : (∑ h ∈ Inj, (winnow w h).card) =
      Subsets.card * ∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card := by
    rw [← Finset.sum_fiberwise_of_maps_to hpart]
    rw [Finset.sum_congr rfl fun S hS => (hfiber S hS).1, Finset.sum_const, smul_eq_mul]
  have hcard : Inj.card = Subsets.card * n.factorial := by
    rw [Finset.card_eq_sum_ones, ← Finset.sum_fiberwise_of_maps_to hpart]
    simp_rw [Finset.sum_const, smul_eq_mul, mul_one]
    rw [Finset.sum_congr rfl fun S hS => (hfiber S hS).2, Finset.sum_const, smul_eq_mul]
  change (∑ h ∈ Inj, (winnow w h).card) * (w + 1) = Inj.card * ((w + 1) + 2 * (n - w))
  rw [hsum, hcard, mul_assoc, sum_card_winnow_perm n w hw hn, mul_assoc]

/-- **Winnowing density `2 / (w + 1)`** (Schleimer, Wilkerson and Aiken 2003, Section 3.1, the
source's no-ties idealization): for `w ≥ 1`, the expected proportion of positions selected by
winnowing a uniformly random permutation of `n` positions tends to `2 / (w + 1)` as `n → ∞`.

Source: Schleimer, Wilkerson and Aiken (2003), Section 3.1. -/
public theorem tendsto_density_winnow_perm (w : ℕ) (hw : 1 ≤ w) :
    Tendsto (fun n : ℕ =>
        ((∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card : ℕ) : ℝ) /
        (n.factorial * n)) atTop (𝓝 (2 / (w + 1))) := by
  have hw1 : (0 : ℝ) < (w : ℝ) + 1 := by positivity
  have hlim : Tendsto (fun n : ℕ => (2 : ℝ) / ((w : ℝ) + 1) +
      ((1 : ℝ) - (w : ℝ)) / (((w : ℝ) + 1) * (n : ℝ)))
      atTop (𝓝 (2 / ((w : ℝ) + 1))) := by
    have h0 : Tendsto (fun n : ℕ => ((1 : ℝ) - (w : ℝ)) / ((w : ℝ) + 1) * ((n : ℝ)⁻¹))
        atTop (𝓝 0) := by
      simpa only [mul_zero, Function.comp_def] using
        (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul
          (((1 : ℝ) - (w : ℝ)) / ((w : ℝ) + 1))
    have hadd := tendsto_const_nhds (x := (2 : ℝ) / ((w : ℝ) + 1)).add h0
    rw [add_zero] at hadd
    refine hadd.congr fun n => ?_
    rw [div_eq_mul_inv (1 - (w : ℝ)), div_eq_mul_inv (1 - (w : ℝ)), mul_inv]
    ring
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop w] with n hn
  have hsum : ((∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card : ℕ) : ℝ) *
      ((w : ℝ) + 1) = (n.factorial : ℝ) * (((w : ℝ) + 1) + 2 * ((n : ℝ) - (w : ℝ))) := by
    have h := sum_card_winnow_perm n w hw hn
    have hR : (((∑ σ : Equiv.Perm (Fin n),
        (winnow w fun x => σ x).card) * (w + 1) : ℕ) : ℝ) =
        ((n.factorial * ((w + 1) + 2 * (n - w)) : ℕ) : ℝ) := by exact_mod_cast h
    rw [Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_add, Nat.cast_add,
      Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hn] at hR
    exact hR
  have hfac : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
  have hw1' : ((w : ℝ) + 1) ≠ 0 := hw1.ne'
  have hval : ((∑ σ : Equiv.Perm (Fin n), (winnow w fun x => σ x).card : ℕ) : ℝ) =
      (n.factorial : ℝ) * (((w : ℝ) + 1) + 2 * ((n : ℝ) - (w : ℝ))) / ((w : ℝ) + 1) := by
    rw [eq_div_iff hw1']; exact hsum
  rw [hval]
  field_simp [hfac, hn0, hw1']
  ring

/-! ### Helper lemmas for Theorem 1 (`density_local_ge`) -/

omit [LinearOrder H] in
/-- The number of hash sequences `h : Fin n → H` for which `S` selects offset `r` on window `i`
equals `(#{u : Fin w → H | S u = r}) * |H|^(n - w)`. -/
private lemma card_window_sel_eq [Fintype H] {n w : ℕ}
    (S : (Fin w → H) → Fin w) (i : ℕ) (hi : i + w ≤ n) (r : Fin w) :
    (Finset.univ.filter fun h : Fin n → H => S (window w h i hi) = r).card =
      (Finset.univ.filter fun u : Fin w → H => S u = r).card *
        (Fintype.card H) ^ (n - w) := by
  classical
  let W : Finset (Fin n) := Finset.univ.filter fun x : Fin n => i ≤ x.1 ∧ x.1 < i + w
  have hW_card : W.card = w := by
    rw [← Fintype.card_fin w, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : Fin n) (hx : x ∈ W) =>
        (⟨x.1 - i, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin w)) ?_ ?_ ?_
    · intro x _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h₁ := (Finset.mem_filter.mp hx₁).2
      have h₂ := (Finset.mem_filter.mp hx₂).2
      have hv := congrArg Fin.val heq; dsimp at hv
      exact Fin.ext (by omega)
    · intro j _
      refine ⟨⟨i + j.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  have hWc_card : Wᶜ.card = n - w := by
    rw [Finset.card_compl, Fintype.card_fin, hW_card]
  let A := Finset.univ.filter fun u : Fin w → H => S u = r
  let B := (Finset.univ : Finset (↥(Wᶜ) → H))
  have hcardB : B.card = (Fintype.card H) ^ (n - w) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hWc_card]
  rw [← hcardB, ← Finset.card_product]
  refine Finset.card_bij
    (fun h _ => (window w h i hi, fun x : ↥(Wᶜ) => h x.1)) ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _⟩
  · intro h₁ _ h₂ _ heq
    have h1 := congrArg Prod.fst heq
    have h2 := congrArg Prod.snd heq
    funext x
    by_cases hx : x ∈ W
    · have hxr := (Finset.mem_filter.mp hx).2
      have hv := congrFun h1 ⟨x.1 - i, by omega⟩
      have hidx : (⟨i + (x.1 - i), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
      simpa only [window, hidx] using hv
    · exact congrFun h2 ⟨x, Finset.mem_compl.mpr hx⟩
  · rintro ⟨u, v⟩ huv
    have hu : S u = r := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
    let h : Fin n → H := fun x =>
      if hx : i ≤ x.1 ∧ x.1 < i + w then u ⟨x.1 - i, by omega⟩
      else v ⟨x, Finset.mem_compl.mpr (by simp [W, hx])⟩
    have hwin : window w h i hi = u := by
      funext j
      have hj : i ≤ i + j.1 ∧ i + j.1 < i + w := by omega
      simp [window, h, hj]
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwin, hu]⟩,
      Prod.ext hwin ?_⟩
    funext ⟨x, hx⟩
    have hnot : ¬ (i ≤ x.1 ∧ x.1 < i + w) := by
      have := Finset.mem_compl.mp hx
      simpa [W] using this
    simp [h, hnot]

omit [LinearOrder H] in
/-- For two disjoint windows starting at `i` and `j` (`i + w ≤ j`, `j + w ≤ n`), the number of
`h : Fin n → H` with `S (window i) < S (window j)` equals
`#{(u, v) | S u < S v} * |H|^(n - 2 * w)`. -/
private lemma card_disjoint_window_lt [Fintype H] {n w : ℕ}
    (S : (Fin w → H) → Fin w) (i j : ℕ) (hij : i + w ≤ j) (hj : j + w ≤ n) :
    (Finset.univ.filter fun h : Fin n → H =>
        S (window w h i (by omega)) < S (window w h j hj)).card =
      (Finset.univ.filter fun p : (Fin w → H) × (Fin w → H) => S p.1 < S p.2).card *
        (Fintype.card H) ^ (n - 2 * w) := by
  classical
  let W₁ : Finset (Fin n) := Finset.univ.filter fun x : Fin n => i ≤ x.1 ∧ x.1 < i + w
  let W₂ : Finset (Fin n) := Finset.univ.filter fun x : Fin n => j ≤ x.1 ∧ x.1 < j + w
  have hdisj : Disjoint W₁ W₂ := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    have h₁ := (Finset.mem_filter.mp hx₁).2
    have h₂ := (Finset.mem_filter.mp hx₂).2
    omega
  have hW₁_card : W₁.card = w := by
    rw [← Fintype.card_fin w, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : Fin n) (hx : x ∈ W₁) =>
        (⟨x.1 - i, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin w)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h₁ := (Finset.mem_filter.mp hx₁).2; have h₂ := (Finset.mem_filter.mp hx₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro r _
      exact ⟨⟨i + r.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  have hW₂_card : W₂.card = w := by
    rw [← Fintype.card_fin w, ← Finset.card_univ]
    refine Finset.card_bij (fun (x : Fin n) (hx : x ∈ W₂) =>
        (⟨x.1 - j, by have := (Finset.mem_filter.mp hx).2; omega⟩ : Fin w)) ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro x₁ hx₁ x₂ hx₂ heq
      have h₁ := (Finset.mem_filter.mp hx₁).2; have h₂ := (Finset.mem_filter.mp hx₂).2
      have hv := congrArg Fin.val heq; dsimp at hv; exact Fin.ext (by omega)
    · intro r _
      exact ⟨⟨j + r.1, by omega⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega, by dsimp; omega⟩,
        Fin.ext (by dsimp; omega)⟩
  let W := W₁ ∪ W₂
  have hWc_card : Wᶜ.card = n - 2 * w := by
    rw [Finset.card_compl, Fintype.card_fin, Finset.card_union_of_disjoint hdisj,
      hW₁_card, hW₂_card, two_mul]
  let B := (Finset.univ : Finset (↥(Wᶜ) → H))
  have hcardB : B.card = (Fintype.card H) ^ (n - 2 * w) := by
    rw [Finset.card_univ, Fintype.card_fun, Fintype.card_coe, hWc_card]
  rw [← hcardB, ← Finset.card_product]
  refine Finset.card_bij
    (fun h _ => ((window w h i (by omega), window w h j hj), fun x : ↥(Wᶜ) => h x.1)) ?_ ?_ ?_
  · intro h hh
    exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (Finset.mem_filter.mp hh).2⟩, Finset.mem_univ _⟩
  · intro h₁ _ h₂ _ heq
    have hp1 := congrArg (fun z => z.1.1) heq
    have hp2 := congrArg (fun z => z.1.2) heq
    have hv := congrArg Prod.snd heq
    funext x
    by_cases hx₁ : x ∈ W₁
    · have hxr := (Finset.mem_filter.mp hx₁).2
      have hidx : (⟨i + (x.1 - i), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
      simpa only [window, hidx] using congrFun hp1 ⟨x.1 - i, by omega⟩
    · by_cases hx₂ : x ∈ W₂
      · have hxr := (Finset.mem_filter.mp hx₂).2
        have hidx : (⟨j + (x.1 - j), by omega⟩ : Fin n) = x := Fin.ext (by dsimp; omega)
        simpa only [window, hidx] using congrFun hp2 ⟨x.1 - j, by omega⟩
      · exact congrFun hv ⟨x, Finset.mem_compl.mpr (by simp [W, hx₁, hx₂])⟩
  · rintro ⟨⟨u, v⟩, rest⟩ huv
    have hlt : S u < S v := (Finset.mem_filter.mp (Finset.mem_product.mp huv).1).2
    let h : Fin n → H := fun x =>
      if hx₁ : i ≤ x.1 ∧ x.1 < i + w then u ⟨x.1 - i, by omega⟩
      else if hx₂ : j ≤ x.1 ∧ x.1 < j + w then v ⟨x.1 - j, by omega⟩
      else rest ⟨x, Finset.mem_compl.mpr (by simp [W, W₁, W₂, hx₁, hx₂])⟩
    have hwin₁ : window w h i (by omega) = u := by
      funext r
      have hr : i ≤ i + r.1 ∧ i + r.1 < i + w := by omega
      simp [window, h, hr]
    have hwin₂ : window w h j hj = v := by
      funext r
      have hr1 : ¬ (i ≤ j + r.1 ∧ j + r.1 < i + w) := by omega
      have hr2 : j ≤ j + r.1 ∧ j + r.1 < j + w := by omega
      simp [window, h, hr1, hr2]
    refine ⟨h, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [hwin₁, hwin₂]; exact hlt⟩,
      Prod.ext (Prod.ext hwin₁ hwin₂) ?_⟩
    funext ⟨x, hx⟩
    have hnot : ¬ (i ≤ x.1 ∧ x.1 < i + w) ∧ ¬ (j ≤ x.1 ∧ x.1 < j + w) := by
      have := Finset.mem_compl.mp hx
      simpa [W, W₁, W₂] using this
    simp [h, hnot.1, hnot.2]

omit [LinearOrder H] in
/-- Pointwise lower bound on `#(F n h)` from `k` disjoint windows plus extra selections
whenever `S(W_m) < S(W_{m+1})`. -/
private lemma card_local_ge_blocks {n w k : ℕ} (hw : 1 ≤ w) (hkw : k * w ≤ n)
    (S : (Fin w → H) → Fin w) (F : ∀ n, (Fin n → H) → Finset ℕ) (hF : IsLocal S F)
    (h : Fin n → H) :
    k + ((Finset.range (k - 1)).filter fun m =>
      ∃ hm : (m + 1) * w + w ≤ n,
        S (window w h (m * w) (by rw [add_mul, one_mul] at hm; omega)) <
          S (window w h ((m + 1) * w) hm)).card ≤
      (F n h).card := by
  classical
  have hmw : ∀ {m}, m < k → m * w + w ≤ n := fun {m} hm => by
    have h1 : (m + 1) * w ≤ k * w := Nat.mul_le_mul_right w hm
    rw [add_mul, one_mul] at h1; omega
  have hmw' : ∀ {m}, (m + 1) * w + w ≤ n → m * w + w ≤ n := fun hm => by
    rw [add_mul, one_mul] at hm; omega
  have hq_le : ∀ {m} (hm : (m + 1) * w + w ≤ n) (s : ℕ), s < w → m * w + s + 1 + w ≤ n :=
    fun hm s hs => by rw [add_mul, one_mul] at hm; omega
  let P_set : Finset ℕ := (Finset.range k).attach.image fun m =>
    m.1 * w + (S (window w h (m.1 * w) (hmw (Finset.mem_range.mp m.2)))).1
  let Q_idx := (Finset.range (k - 1)).filter fun m =>
    ∃ hm : (m + 1) * w + w ≤ n,
      S (window w h (m * w) (hmw' hm)) < S (window w h ((m + 1) * w) hm)
  let Q_set : Finset ℕ := Q_idx.attach.image fun m =>
    let hm := (Finset.mem_filter.mp m.2).2.choose
    let s := (S (window w h (m.1 * w) (hmw' hm))).1
    let p_m := m.1 * w + s
    p_m + 1 + (S (window w h (p_m + 1)
      (hq_le hm s (S (window w h (m.1 * w) (hmw' hm))).2))).1
  have hP_card : P_set.card = k := by
    rw [Finset.card_image_of_injective, Finset.card_attach, Finset.card_range]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    dsimp at heq
    have h₁ := (S (window w h (m₁ * w) (hmw (Finset.mem_range.mp hm₁)))).2
    have h₂ := (S (window w h (m₂ * w) (hmw (Finset.mem_range.mp hm₂)))).2
    have hdiv : (w * m₁ + (S (window w h (m₁ * w) (hmw (Finset.mem_range.mp hm₁)))).1) / w =
        (w * m₂ + (S (window w h (m₂ * w) (hmw (Finset.mem_range.mp hm₂)))).1) / w := by
      rw [mul_comm w m₁, mul_comm w m₂]; exact congrArg (· / w) heq
    rw [Nat.mul_add_div hw, Nat.mul_add_div hw, Nat.div_eq_of_lt h₁,
      Nat.div_eq_of_lt h₂] at hdiv
    exact Subtype.ext (by omega)
  have hQ_bounds : ∀ (m : {x // x ∈ Q_idx}),
      let hm := (Finset.mem_filter.mp m.2).2.choose
      let s := (S (window w h (m.1 * w) (hmw' hm))).1
      let q := m.1 * w + s + 1 +
        (S (window w h (m.1 * w + s + 1) (hq_le hm s
          (S (window w h (m.1 * w) (hmw' hm))).2))).1
      m.1 * w + s < q ∧ q < (m.1 + 1) * w + (S (window w h ((m.1 + 1) * w) hm)).1 := by
    intro m
    dsimp only
    set hm := (Finset.mem_filter.mp m.2).2.choose
    have hlt : (S (window w h (m.1 * w) (hmw' hm))).1 <
        (S (window w h ((m.1 + 1) * w) hm)).1 := (Finset.mem_filter.mp m.2).2.choose_spec
    have hsq := (S (window w h (m.1 * w + (S (window w h (m.1 * w) (hmw' hm))).1 + 1)
      (hq_le hm _ (S (window w h (m.1 * w) (hmw' hm))).2))).2
    have hmul : (m.1 + 1) * w = m.1 * w + w := by ring
    omega
  have hQ_card : Q_set.card = Q_idx.card := by
    rw [Finset.card_image_of_injective, Finset.card_attach]
    intro ⟨m₁, hm₁⟩ ⟨m₂, hm₂⟩ heq
    dsimp only at heq
    have hb₁ := hQ_bounds ⟨m₁, hm₁⟩
    have hb₂ := hQ_bounds ⟨m₂, hm₂⟩
    dsimp only at hb₁ hb₂
    by_contra hne
    have hne' : m₁ ≠ m₂ := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · rcases eq_or_lt_of_le (show m₁ + 1 ≤ m₂ by omega) with rfl | hlt2
      · omega
      · have hs1' := (S (window w h ((m₁ + 1) * w) (Finset.mem_filter.mp hm₁).2.choose)).2
        have hmul : (m₁ + 2) * w ≤ m₂ * w := Nat.mul_le_mul_right w (by omega)
        have : (m₁ + 1) * w + w = (m₁ + 2) * w := by ring
        omega
    · rcases eq_or_lt_of_le (show m₂ + 1 ≤ m₁ by omega) with rfl | hlt2
      · omega
      · have hs2' := (S (window w h ((m₂ + 1) * w) (Finset.mem_filter.mp hm₂).2.choose)).2
        have hmul : (m₂ + 2) * w ≤ m₁ * w := Nat.mul_le_mul_right w (by omega)
        have : (m₂ + 1) * w + w = (m₂ + 2) * w := by ring
        omega
  have hdisjPQ : Disjoint P_set Q_set := by
    rw [Finset.disjoint_left]
    intro x hxP hxQ
    obtain ⟨⟨m₁, hm₁⟩, _, rfl⟩ := Finset.mem_image.mp hxP
    obtain ⟨⟨m₂, hm₂⟩, _, hxQeq⟩ := Finset.mem_image.mp hxQ
    dsimp only at hxQeq
    have hb₂ := hQ_bounds ⟨m₂, hm₂⟩
    dsimp only at hb₂
    have hs1 := (S (window w h (m₁ * w) (hmw (Finset.mem_range.mp hm₁)))).2
    rcases lt_trichotomy m₁ m₂ with hlt | rfl | hgt
    · have hmul : (m₁ + 1) * w ≤ m₂ * w := Nat.mul_le_mul_right w hlt
      rw [add_mul, one_mul] at hmul
      omega
    · omega
    · rcases eq_or_lt_of_le (show m₂ + 1 ≤ m₁ by omega) with rfl | hgt2
      · omega
      · have hs2' := (S (window w h ((m₂ + 1) * w) (Finset.mem_filter.mp hm₂).2.choose)).2
        have hmul : (m₂ + 2) * w ≤ m₁ * w := Nat.mul_le_mul_right w (by omega)
        have : (m₂ + 1) * w + w = (m₂ + 2) * w := by ring
        omega
  have hsub : P_set ∪ Q_set ⊆ F n h := by
    refine Finset.union_subset ?_ ?_
    · intro x hx
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hF n h).1 (mem_localSel_of_le S h (m * w) _ hw)
    · intro x hx
      obtain ⟨⟨m, hm⟩, _, rfl⟩ := Finset.mem_image.mp hx
      exact (hF n h).1 (mem_localSel_of_le S h _ _ hw)
  calc
    k + Q_idx.card = P_set.card + Q_set.card := by rw [hP_card, hQ_card]
    _ = (P_set ∪ Q_set).card := (Finset.card_union_of_disjoint hdisjPQ).symm
    _ ≤ (F n h).card := Finset.card_le_card hsub

set_option linter.unusedSectionVars false in
/-- **Lower bound for local algorithms** (Schleimer, Wilkerson and Aiken 2003, Theorem 1): for a
finite nonempty linear order `H` of hash values, `w ≥ 1`, any selection function `S` and any
local algorithm `F` with selection function `S`, under i.i.d. uniform hashes (`h` uniform on
`Fin n → H`, ties allowed) the density is at least `1.5 / (w + 1)`: for every `ε > 0`, for all
large `n`, `E[#F h] / n ≥ 1.5 / (w + 1) - ε`.

Source: Schleimer, Wilkerson and Aiken (2003), Theorem 1. -/
public theorem density_local_ge [Fintype H] [Nonempty H] (w : ℕ) (hw : 1 ≤ w)
    (S : (Fin w → H) → Fin w) (F : ∀ n, (Fin n → H) → Finset ℕ)
    (hF : IsLocal S F) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, 1.5 / (w + 1) - ε ≤
      ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ) / ((Fintype.card H : ℝ) ^ n * n) := by
  classical
  set N : ℕ := Fintype.card H
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast Fintype.card_pos (α := H)
  -- Let `c r = #{u : Fin w → H | S u = r}` and pick `r₀ : Fin w` maximizing `c r`.
  let c : Fin w → ℕ := fun r => (Finset.univ.filter fun u : Fin w → H => S u = r).card
  obtain ⟨r₀, _, hr₀_max⟩ :=
    Finset.exists_max_image Finset.univ c ⟨⟨0, hw⟩, Finset.mem_univ _⟩
  set M : ℝ := (c r₀ : ℝ) / (N : ℝ) ^ w
  have hsum_c : ∑ r : Fin w, c r = N ^ w := by
    have h := Finset.card_eq_sum_card_fiberwise
      (f := S) (s := (Finset.univ : Finset (Fin w → H))) (t := Finset.univ)
      (fun _ _ => Finset.mem_univ _)
    simpa only [Finset.card_univ, Fintype.card_fun, Fintype.card_fin, c] using h.symm
  -- Pair-ordering count: `2 * #{(u, v) | S u < S v} + ∑ r, (c r)^2 = N^(2*w)`.
  set ltCount : ℕ :=
    (Finset.univ.filter fun p : (Fin w → H) × (Fin w → H) => S p.1 < S p.2).card
  have hlt_ge : ((N : ℝ) ^ (2 * w)) * (1 - M) / 2 ≤ (ltCount : ℝ) := by
    let P_lt := Finset.univ.filter fun p : (Fin w → H) × (Fin w → H) => S p.1 < S p.2
    let P_gt := Finset.univ.filter fun p : (Fin w → H) × (Fin w → H) => S p.2 < S p.1
    let P_eq := Finset.univ.filter fun p : (Fin w → H) × (Fin w → H) => S p.1 = S p.2
    have hgt_eq : P_gt.card = P_lt.card :=
      Finset.card_bij (fun p _ => (p.2, p.1))
        (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2⟩)
        (fun p₁ _ p₂ _ h => Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
        (fun p hp => ⟨(p.2, p.1), Finset.mem_filter.mpr ⟨Finset.mem_univ _,
          (Finset.mem_filter.mp hp).2⟩, rfl⟩)
    have hdisj1 : Disjoint P_lt P_gt := Finset.disjoint_filter.mpr fun _ _ h1 h2 => lt_asymm h1 h2
    have hdisj2 : Disjoint (P_lt ∪ P_gt) P_eq := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      have heq := (Finset.mem_filter.mp h2).2
      rcases Finset.mem_union.mp h1 with hlt | hgt
      · exact ne_of_lt (Finset.mem_filter.mp hlt).2 heq
      · exact ne_of_gt (Finset.mem_filter.mp hgt).2 heq
    have hunion : P_lt ∪ P_gt ∪ P_eq = Finset.univ := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true,
        P_lt, P_gt, P_eq]
      rcases lt_trichotomy (S p.1) (S p.2) with h | h | h
      · exact Or.inl (Or.inl h)
      · exact Or.inr h
      · exact Or.inl (Or.inr h)
    have htot : 2 * ltCount + P_eq.card = N ^ (2 * w) := by
      have h1 := congrArg Finset.card hunion
      rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj1, hgt_eq,
        Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, ← pow_add,
        ← two_mul P_lt.card, ← two_mul w] at h1
      exact h1
    have heq_card : P_eq.card = ∑ r : Fin w, c r * c r := by
      have hfib := Finset.card_eq_sum_card_fiberwise
        (f := fun p : (Fin w → H) × (Fin w → H) => S p.1)
        (s := P_eq) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      rw [hfib]
      refine Finset.sum_congr rfl fun r _ => ?_
      have hprod : P_eq.filter (fun p => S p.1 = r) =
          (Finset.univ.filter fun u : Fin w → H => S u = r) ×ˢ
          (Finset.univ.filter fun v : Fin w → H => S v = r) := by
        ext ⟨u, v⟩
        simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and, P_eq]
        exact ⟨fun ⟨h1, h2⟩ => ⟨h2, h1.symm.trans h2⟩,
          fun ⟨h1, h2⟩ => ⟨h1.trans h2.symm, h1⟩⟩
      rw [hprod, Finset.card_product]
    have hsq_le : ∑ r : Fin w, c r * c r ≤ c r₀ * N ^ w := by
      calc
        ∑ r : Fin w, c r * c r ≤ ∑ r : Fin w, c r₀ * c r :=
          Finset.sum_le_sum fun r _ => Nat.mul_le_mul_right (c r) (hr₀_max r (Finset.mem_univ _))
        _ = c r₀ * ∑ r : Fin w, c r := (Finset.mul_sum _ _ _).symm
        _ = c r₀ * N ^ w := by rw [hsum_c]
    have htotR : (2 : ℝ) * (ltCount : ℝ) + (P_eq.card : ℝ) = (N : ℝ) ^ (2 * w) := by
      exact_mod_cast htot
    have hsqR : (P_eq.card : ℝ) ≤ (c r₀ : ℝ) * (N : ℝ) ^ w := by
      rw [heq_card]; exact_mod_cast hsq_le
    have hM_eq : (c r₀ : ℝ) * (N : ℝ) ^ w = (N : ℝ) ^ (2 * w) * M := by
      dsimp only [M]
      rw [two_mul, pow_add]
      field_simp [pow_ne_zero w hN_pos.ne']
    linarith
  -- Choose `n₀` large enough so that `n ≥ 2 * w` and `2 * w / ((w + 0.5) * n) ≤ ε`.
  obtain ⟨K, hK⟩ := exists_nat_gt (2 * (w : ℝ) / (((w : ℝ) + 1 / 2) * ε))
  filter_upwards [Filter.eventually_ge_atTop (max (2 * w) (max K 1))] with n hn
  have hn2w : 2 * w ≤ n := le_trans (le_max_left _ _) hn
  have hnK : K ≤ n := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hn
  have hn1 : 1 ≤ n := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hn
  have hNn_pos : (0 : ℝ) < (N : ℝ) ^ n := pow_pos hN_pos n
  -- **Bound 2**: summing over all `j < n + 1 - w` where `S (window j) = r₀`.
  have hbound2 : ((n + 1 - w : ℕ) : ℝ) * M * (N : ℝ) ^ n ≤
      ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ) := by
    have h1 : ∀ h : Fin n → H,
        ((Finset.range (n + 1 - w)).filter fun j =>
          ∃ hj : j + w ≤ n, S (window w h j hj) = r₀).card ≤ (F n h).card := by
      intro h
      refine Finset.card_le_card_of_injOn (fun j => j + r₀.1) ?_ ?_
      · intro j hj
        obtain ⟨_, hj_le, hSj⟩ := Finset.mem_filter.mp hj
        have hmem := mem_localSel_of_le S h j hj_le hw
        rw [hSj] at hmem
        exact (hF n h).1 hmem
      · intro j₁ _ j₂ _ heq; dsimp at heq; omega
    have hsum1 : ∑ j ∈ Finset.range (n + 1 - w),
        (Finset.univ.filter fun h : Fin n → H =>
          ∃ hj : j + w ≤ n, S (window w h j hj) = r₀).card ≤
        ∑ h : Fin n → H, (F n h).card := by
      have hle := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => h1 h
      simp_rw [Finset.card_filter] at hle
      rw [Finset.sum_comm] at hle
      simpa only [← Finset.card_filter] using hle
    have hterm : ∀ j ∈ Finset.range (n + 1 - w),
        (Finset.univ.filter fun h : Fin n → H =>
          ∃ hj : j + w ≤ n, S (window w h j hj) = r₀).card = c r₀ * N ^ (n - w) := by
      intro j hj
      have hj_le : j + w ≤ n := by have := Finset.mem_range.mp hj; omega
      have heq : (Finset.univ.filter fun h : Fin n → H =>
          ∃ hj' : j + w ≤ n, S (window w h j hj') = r₀) =
          (Finset.univ.filter fun h : Fin n → H => S (window w h j hj_le) = r₀) := by
        ext h; simp [hj_le]
      rw [heq]
      exact card_window_sel_eq S j hj_le r₀
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum1
    have hsum1R : ((n + 1 - w : ℕ) : ℝ) * ((c r₀ : ℝ) * (N : ℝ) ^ (n - w)) ≤
        ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ) := by exact_mod_cast hsum1
    have hpow : (N : ℝ) ^ w * (N : ℝ) ^ (n - w) = (N : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' (by omega : w ≤ n)]
    have hrew : ((n + 1 - w : ℕ) : ℝ) * M * (N : ℝ) ^ n =
        ((n + 1 - w : ℕ) : ℝ) * ((c r₀ : ℝ) * (N : ℝ) ^ (n - w)) := by
      dsimp only [M]
      rw [← hpow]
      field_simp [pow_ne_zero w hN_pos.ne']
    linarith
  -- **Bound 1**: `k = n / w` disjoint windows plus extra selections when `S(W_m) < S(W_{m+1})`.
  set k : ℕ := n / w
  have hk_ge2 : 2 ≤ k := (Nat.le_div_iff_mul_le hw).mpr (by omega)
  have hkw_le : k * w ≤ n := Nat.div_mul_le_self n w
  have hbound1 : ((k : ℝ) + ((k - 1 : ℕ) : ℝ) * (1 - M) / 2) * (N : ℝ) ^ n ≤
      ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ) := by
    have hper_h : ∀ h : Fin n → H,
        k + ((Finset.range (k - 1)).filter fun m =>
          ∃ hm : (m + 1) * w + w ≤ n,
            S (window w h (m * w) (by nlinarith)) < S (window w h ((m + 1) * w) hm)).card ≤
          (F n h).card := fun h => card_local_ge_blocks hw hkw_le S F hF h
    have hsum_h := Finset.sum_le_sum fun h (_ : h ∈ Finset.univ) => hper_h h
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, smul_eq_mul] at hsum_h
    have hswap : (∑ h : Fin n → H,
        ((Finset.range (k - 1)).filter fun m =>
          ∃ hm : (m + 1) * w + w ≤ n,
            S (window w h (m * w) (by nlinarith)) < S (window w h ((m + 1) * w) hm)).card) =
        (k - 1) * (ltCount * N ^ (n - 2 * w)) := by
      simp_rw [Finset.card_filter]
      rw [Finset.sum_comm]
      have hterm : ∀ m ∈ Finset.range (k - 1),
          (∑ h : Fin n → H,
            if ∃ hm : (m + 1) * w + w ≤ n,
                S (window w h (m * w) (by nlinarith)) < S (window w h ((m + 1) * w) hm)
            then 1 else 0) = ltCount * N ^ (n - 2 * w) := by
        intro m hm
        have hm_lt := Finset.mem_range.mp hm
        have hmw : (m + 1) * w + w ≤ n := by
          have : (m + 2) * w ≤ k * w := Nat.mul_le_mul_right w (by omega)
          linarith
        rw [← Finset.card_filter]
        have heq : (Finset.univ.filter fun h : Fin n → H =>
            ∃ hm' : (m + 1) * w + w ≤ n,
              S (window w h (m * w) (by nlinarith)) < S (window w h ((m + 1) * w) hm')) =
            (Finset.univ.filter fun h : Fin n → H =>
              S (window w h (m * w) (by nlinarith)) < S (window w h ((m + 1) * w) hmw)) := by
          ext h; simp [hmw]
        rw [heq]
        exact card_disjoint_window_lt S (m * w) ((m + 1) * w) (by linarith) hmw
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_range, smul_eq_mul]
    rw [hswap] at hsum_h
    have hsumR : (N : ℝ) ^ n * (k : ℝ) +
        ((k - 1 : ℕ) : ℝ) * ((ltCount : ℝ) * (N : ℝ) ^ (n - 2 * w)) ≤
        ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ) := by exact_mod_cast hsum_h
    have hpow2 : (N : ℝ) ^ (2 * w) * (N : ℝ) ^ (n - 2 * w) = (N : ℝ) ^ n := by
      rw [← pow_add, Nat.add_sub_cancel' hn2w]
    have hterm_ge : ((k - 1 : ℕ) : ℝ) * (1 - M) / 2 * (N : ℝ) ^ n ≤
        ((k - 1 : ℕ) : ℝ) * ((ltCount : ℝ) * (N : ℝ) ^ (n - 2 * w)) := by
      have h1 : (N : ℝ) ^ (2 * w) * (1 - M) / 2 * (N : ℝ) ^ (n - 2 * w) ≤
          (ltCount : ℝ) * (N : ℝ) ^ (n - 2 * w) :=
        mul_le_mul_of_nonneg_right hlt_ge (by positivity)
      have h2 : (N : ℝ) ^ (2 * w) * (1 - M) / 2 * (N : ℝ) ^ (n - 2 * w) =
          (1 - M) / 2 * (N : ℝ) ^ n := by
        rw [← hpow2]; ring
      rw [h2] at h1
      have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg (k - 1))
      linarith
    linarith
  -- Combine Bound 1 (weight `w`) and Bound 2 (weight `1/2`): `M` cancels out!
  have hwk_ge : (n : ℝ) - (w : ℝ) ≤ (w : ℝ) * (k : ℝ) := by
    have hdiv : w * k + n % w = n := Nat.div_add_mod n w
    have hmod := Nat.mod_lt n hw
    have hnat : n ≤ w * k + w := by omega
    have hR : (n : ℝ) ≤ (w : ℝ) * (k : ℝ) + (w : ℝ) := by exact_mod_cast hnat
    linarith
  have hwk1_ge : (n : ℝ) - 2 * (w : ℝ) ≤ (w : ℝ) * ((k - 1 : ℕ) : ℝ) := by
    have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; simp
    rw [hk1]
    linarith
  have hn1w_ge : (n : ℝ) - 2 * (w : ℝ) ≤ ((n + 1 - w : ℕ) : ℝ) := by
    have hnat : n - 2 * w ≤ n + 1 - w := by omega
    have hR : ((n + 1 - w : ℕ) : ℝ) = (n : ℝ) + 1 - (w : ℝ) := by
      rw [Nat.cast_sub (by omega)]; push_cast; rfl
    linarith
  have hM_nn : 0 ≤ M := by positivity
  have hM_le1 : M ≤ 1 := by
    dsimp only [M]
    rw [div_le_one (pow_pos hN_pos w)]
    have hle : c r₀ ≤ N ^ w := by
      rw [← hsum_c]
      exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ r₀)
    exact_mod_cast hle
  set S_tot : ℝ := ((∑ h : Fin n → H, (F n h).card : ℕ) : ℝ)
  have hcomb :
      (1.5 * (n : ℝ) - 2 * (w : ℝ)) * (N : ℝ) ^ n ≤ ((w : ℝ) + 1 / 2) * S_tot := by
    have h1 := mul_le_mul_of_nonneg_left hbound1 (Nat.cast_nonneg w)
    have h2 := mul_le_mul_of_nonneg_left hbound2 (by norm_num : (0 : ℝ) ≤ 1 / 2)
    have h3 : ((n : ℝ) - 2 * (w : ℝ)) * ((1 - M) / 2) ≤
        (w : ℝ) * ((k - 1 : ℕ) : ℝ) * ((1 - M) / 2) :=
      mul_le_mul_of_nonneg_right hwk1_ge (by linarith)
    have h4 : ((n : ℝ) - 2 * (w : ℝ)) * (M / 2) ≤
        ((n + 1 - w : ℕ) : ℝ) * (M / 2) :=
      mul_le_mul_of_nonneg_right hn1w_ge (by linarith)
    have h5 : (1.5 * (n : ℝ) - 2 * (w : ℝ)) ≤
        (w : ℝ) * (k : ℝ) + (w : ℝ) * ((k - 1 : ℕ) : ℝ) * ((1 - M) / 2) +
          ((n + 1 - w : ℕ) : ℝ) * (M / 2) := by linarith
    have h6 := mul_le_mul_of_nonneg_right h5 hNn_pos.le
    linarith
  -- Divide by `(w + 1/2) * N^n * n` and compare `1.5 / (w + 1/2) ≥ 1.5 / (w + 1)`.
  have hw_half : (0 : ℝ) < (w : ℝ) + 1 / 2 := by positivity
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have hdiv : 1.5 / ((w : ℝ) + 1 / 2) - 2 * (w : ℝ) / (((w : ℝ) + 1 / 2) * (n : ℝ)) ≤
      S_tot / ((N : ℝ) ^ n * (n : ℝ)) := by
    have hden_pos : (0 : ℝ) < ((w : ℝ) + 1 / 2) * ((N : ℝ) ^ n * (n : ℝ)) := by positivity
    rw [le_div_iff₀ (by positivity)]
    have hmul : (1.5 / ((w : ℝ) + 1 / 2) - 2 * (w : ℝ) / (((w : ℝ) + 1 / 2) * (n : ℝ))) *
        ((N : ℝ) ^ n * (n : ℝ)) =
        (1.5 * (n : ℝ) - 2 * (w : ℝ)) * (N : ℝ) ^ n / ((w : ℝ) + 1 / 2) := by
      field_simp [hw_half.ne', hn_pos.ne']
    rw [hmul, div_le_iff₀ hw_half]
    linarith
  have hhalf_ge : 1.5 / ((w : ℝ) + 1) ≤ 1.5 / ((w : ℝ) + 1 / 2) :=
    div_le_div_of_nonneg_left (by norm_num) hw_half (by linarith)
  have herr : 2 * (w : ℝ) / (((w : ℝ) + 1 / 2) * (n : ℝ)) ≤ ε := by
    have hKn : (2 * (w : ℝ) / (((w : ℝ) + 1 / 2) * ε)) < (n : ℝ) :=
      lt_of_lt_of_le hK (by exact_mod_cast hnK)
    rw [div_le_iff₀ (by positivity)]
    have h1 := (div_lt_iff₀ (by positivity)).mp hKn
    linarith
  linarith

end WantedExt.Biology.ComputationalBiology.WinnowingFingerprintWanted
