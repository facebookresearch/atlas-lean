/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Morse inequalities

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Attribution and modification notice (Apache License 2.0, Section 4):
taken from leanprover/lean-eval at commit
38361be884302c7edce1908c4aef8296eb2cb27e, module `LeanEval.Geometry.MorseInequalities` —
morse_inequality (manifest `manifests/problems/morse_inequality.toml`, rev 1, submitter Kim
Morrison, status archived) —
distributed under the Apache License, Version 2.0. lean-eval ships no
`NOTICE` file. Changes made: placed the declarations in the
`MathlibExt.Geometry.MorseInequalitiesWanted` namespace, moved the helper definitions to
`MathlibExt.Geometry.MorseTheorySharedDefs`, and added a proof. Mathematical statements are
unchanged.
Source: M. Morse, The Calculus of Variations in the Large, AMS Colloq. Publ. 18 (1934).
Listed as §40 in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf).
-/
module

public import MathlibExt.Geometry.MorseTheorySharedDefs
import MathlibExt.Geometry.Manifold.MorseInequalities.CriticalLevel

@[expose] public section

open MathlibExt.Geometry.MorseTheoryShared

namespace MathlibExt.Geometry.MorseInequalitiesWanted
namespace Geometry
namespace MorseInequalities

/-!
# Morse inequalities (Marston Morse, 1934)

Let $f$ be a Morse function on a closed smooth manifold $M$ modelled on a finite-dimensional real
space, let $c_j$ be the number of critical points of $f$ of Morse index $j$, and let $b_j$ be the
$j$-th real Betti number of $M$. Then for every $k$,
$$\sum_{j=0}^{k} (-1)^{k-j} b_j \le \sum_{j=0}^{k} (-1)^{k-j} c_j.$$
This is §40 of O. Knill, *Some Fundamental Theorems in Mathematics*. The helper definitions
(critical points, local Hessians, Morse functions, the Morse index, the counts $c_j$ and the Betti
numbers $b_j$) are in `MathlibExt.Geometry.MorseTheorySharedDefs`.

## Proof

The sublevel sets $M^t = \{f \le t\}$ at regular values $t$ are compared across the finitely
many critical values. Between critical values the relative homology vanishes (gradient-like
flow); crossing a critical level $c$ adds, for each critical point on that level, one pair with
the real homology of $(D^{\lambda}, S^{\lambda-1})$, $\lambda$ its Morse index. Subadditivity of
the alternating sums of relative Betti numbers along the exact sequences of triples then gives
the inequality, by induction on the number of critical values below $t$.

## References

* [J. Milnor, *Morse Theory* (§§3, 5)][milnor1963morse]
-/

open scoped _root_.Manifold ContDiff Topology
open CategoryTheory

/-- **Alternating partial sum.** For a sequence $a_0, a_1, a_2, \dots$ of natural numbers and
$k \in \mathbb{N}$, the alternating partial sum of $a$ up to $k$ is the integer
$\sum_{j=0}^{k} (-1)^{k-j} a_j$. -/
def alternatingPartialSum (a : ℕ → ℕ) (k : ℕ) : ℤ :=
  ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) * (a j : ℤ)

section Proof

open _root_.MathlibExt.Geometry.Manifold.MorseInequalities

-- Adding a pair with vanishing relative homology on top of a pair over the empty set.
private theorem step_acyclic {M : Type} [TopologicalSpace M] {A X : Set M}
    (hAX : A ⊆ X) (hA : HasFiniteRelHomology A ∅) (h : IsAcyclicPair X A) :
    HasFiniteRelHomology X ∅ ∧ ∀ k, relAltSum X ∅ k ≤ relAltSum A ∅ k := by
  obtain ⟨hfin, hle⟩ :=
    hasFiniteRelHomology_and_relAltSum_le_of_triple (Set.empty_subset A) hAX
      h.hasFiniteRelHomology hA
  refine ⟨hfin, fun k => ?_⟩
  have := hle k
  rw [h.relAltSum_eq_zero k, zero_add] at this
  exact this

-- Adding one handle on top of a pair over the empty set.
private theorem step_handle {M : Type} [TopologicalSpace M] {A X : Set M} {d : ℕ}
    (hAX : A ⊆ X) (hA : HasFiniteRelHomology A ∅) (h : IsHandlePair X A d) :
    HasFiniteRelHomology X ∅ ∧ ∀ k, relAltSum X ∅ k ≤
      (if d ≤ k then (-1 : ℤ) ^ (k - d) else 0) + relAltSum A ∅ k := by
  obtain ⟨hfin, hle⟩ :=
    hasFiniteRelHomology_and_relAltSum_le_of_triple (Set.empty_subset A) hAX
      h.hasFiniteRelHomology hA
  refine ⟨hfin, fun k => ?_⟩
  have := hle k
  rw [h.relAltSum_eq k] at this
  exact this

-- A chain of handle attachments.
private theorem step_chain {M : Type} [TopologicalSpace M] (Y : ℕ → Set M)
    (hY : Monotone Y) (d : ℕ → ℕ) (m : ℕ)
    (hstep : ∀ i < m, IsHandlePair (Y (i + 1)) (Y i) (d i)) (h0 : HasFiniteRelHomology (Y 0) ∅) :
    ∀ i ≤ m, HasFiniteRelHomology (Y i) ∅ ∧ ∀ k, relAltSum (Y i) ∅ k ≤ relAltSum (Y 0) ∅ k +
      ∑ l ∈ Finset.range i, (if d l ≤ k then (-1 : ℤ) ^ (k - d l) else 0) := by
  intro i
  induction i with
  | zero => intro _; exact ⟨h0, fun k => by simp⟩
  | succ i ih =>
    intro hi
    obtain ⟨hfin, hle⟩ := ih (Nat.le_of_succ_le hi)
    obtain ⟨hfin', hle'⟩ := step_handle (hY (Nat.le_succ i)) hfin (hstep i hi)
    refine ⟨hfin', fun k => ?_⟩
    rw [Finset.sum_range_succ]
    linarith [hle k, hle' k]

-- The handle contributions, regrouped by index.
private theorem sum_handle_eq {ι : Type*} (s : Finset ι) (d : ι → ℕ) (k : ℕ) :
    ∑ i ∈ s, (if d i ≤ k then (-1 : ℤ) ^ (k - d i) else 0) =
      ∑ j ∈ Finset.range (k + 1),
        (-1 : ℤ) ^ (k - j) * ((s.filter (fun i => d i = j)).card : ℤ) := by
  classical
  simp_rw [Finset.card_filter, Nat.cast_sum, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : d i ≤ k
  · simp only [h, ↓reduceIte]
    rw [Finset.sum_eq_single (d i)]
    · simp
    · intro j _ hj
      simp [Ne.symm hj]
    · intro hn
      exact absurd (Finset.mem_range.2 (Nat.lt_succ_of_le h)) hn
  · simp only [h, ↓reduceIte]
    refine (Finset.sum_eq_zero fun j hj => ?_).symm
    have : d i ≠ j := fun e => h (e ▸ Nat.le_of_lt_succ (Finset.mem_range.1 hj))
    simp [this]

-- The Morse inequalities for every sublevel set at a regular value, by induction on the number
-- of critical values below it.
private theorem sublevel_bound
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (hf : IsMorseFunction I f)
    (Cr : Finset M) (hCr : ∀ x, x ∈ Cr ↔ IsCriticalPoint I f x) :
    ∀ n : ℕ, ∀ t : ℝ, t ∉ Cr.image f → ((Cr.image f).filter (· < t)).card = n →
      HasFiniteRelHomology {x | f x ≤ t} ∅ ∧ ∀ k, relAltSum {x | f x ≤ t} ∅ k ≤
        ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) *
          ((Cr.filter (fun x => f x ≤ t ∧ morseIndex I f x = j)).card : ℤ) := by
  classical
  intro n
  induction n with
  | zero =>
    intro t ht hcard
    have hnone : ∀ x, IsCriticalPoint I f x → t < f x := by
      intro x hx
      by_contra hle
      rcases (not_lt.1 hle).lt_or_eq with hlt | heq
      · have hmem : f x ∈ (Cr.image f).filter (· < t) :=
          Finset.mem_filter.2 ⟨Finset.mem_image_of_mem f ((hCr x).2 hx), hlt⟩
        rw [Finset.card_eq_zero.1 hcard] at hmem
        simp at hmem
      · exact ht (heq ▸ Finset.mem_image_of_mem f ((hCr x).2 hx))
    obtain ⟨a, ha⟩ : ∃ a, ∀ x, a < f x := by
      obtain ⟨B, hB⟩ := (isCompact_range hf.smooth.continuous).bddBelow
      exact ⟨B - 1, fun x => by linarith [hB ⟨x, rfl⟩]⟩
    have hempty : {x | f x ≤ a} = (∅ : Set M) := by
      ext x
      simp [not_le.2 (ha x)]
    have hac := isAcyclicPair_sublevel_of_noCritical (a := a) (b := t) hf.smooth
      (fun x _ hxt hx => absurd hxt (not_le.2 (hnone x hx)))
    rw [hempty] at hac
    refine ⟨hac.hasFiniteRelHomology, fun k => ?_⟩
    rw [hac.relAltSum_eq_zero k]
    refine le_of_eq (Finset.sum_eq_zero fun j _ => ?_).symm
    have : Cr.filter (fun x => f x ≤ t ∧ morseIndex I f x = j) = ∅ := by
      refine Finset.filter_eq_empty_iff.2 fun x hx hxt => ?_
      exact absurd hxt.1 (not_le.2 (hnone x ((hCr x).1 hx)))
    simp [this]
  | succ n ih =>
    intro t ht hcard
    set V := Cr.image f with hVdef
    have hne : (V.filter (· < t)).Nonempty := by
      rw [← Finset.card_pos, hcard]
      omega
    set c := (V.filter (· < t)).max' hne with hcdef
    have hcV : c ∈ V.filter (· < t) := Finset.max'_mem _ _
    have hct : c < t := (Finset.mem_filter.1 hcV).2
    set Vb := V.filter (· < c) with hVbdef
    set δ := (insert (t - c) (Vb.image (fun v => c - v))).min' (Finset.insert_nonempty _ _)
      with hδdef
    have hδpos : 0 < δ := by
      rw [Finset.lt_min'_iff]
      intro y hy
      rcases Finset.mem_insert.1 hy with rfl | hy
      · linarith
      · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.1 hy
        linarith [(Finset.mem_filter.1 hv).2]
    have hδt : δ ≤ t - c := Finset.min'_le _ _ (Finset.mem_insert_self _ _)
    have hδb : ∀ v ∈ V, v < c → δ ≤ c - v := fun v hv hvc =>
      Finset.min'_le _ _ (Finset.mem_insert_of_mem
        (Finset.mem_image_of_mem _ (Finset.mem_filter.2 ⟨hv, hvc⟩)))
    have habove : ∀ v ∈ V, c < v → t < v := by
      intro v hv hcv
      by_contra h
      rcases (not_lt.1 h).lt_or_eq with h | rfl
      · exact absurd (Finset.le_max' _ v (Finset.mem_filter.2 ⟨hv, h⟩)) (not_le.2 hcv)
      · exact ht hv
    have hgap : ∀ x, IsCriticalPoint I f x → f x ≠ c → δ ≤ |f x - c| := by
      intro x hx hne'
      have hv : f x ∈ V := Finset.mem_image_of_mem f ((hCr x).2 hx)
      rcases lt_or_gt_of_ne hne' with h | h
      · rw [abs_sub_comm, abs_of_pos (by linarith)]
        exact hδb _ hv h
      · rw [abs_of_pos (by linarith)]
        linarith [habove _ hv h]
    set L := Cr.filter (fun x => f x = c) with hLdef
    let p : Fin L.card → M := fun i => (L.equivFin.symm i : M)
    have hp_inj : Function.Injective p := fun i j h =>
      L.equivFin.symm.injective (Subtype.ext h)
    have hp : ∀ x, (IsCriticalPoint I f x ∧ f x = c) ↔ x ∈ Set.range p := by
      intro x
      constructor
      · rintro ⟨hx, hxc⟩
        have hxL : x ∈ L := Finset.mem_filter.2 ⟨(hCr x).2 hx, hxc⟩
        exact ⟨L.equivFin ⟨x, hxL⟩, by simp [p]⟩
      · rintro ⟨i, rfl⟩
        have hi := (L.equivFin.symm i).2
        exact ⟨(hCr _).1 (Finset.mem_filter.1 hi).1, (Finset.mem_filter.1 hi).2⟩
    obtain ⟨ε, hε, hεδ, Y, hY, hY0, hYm, hac, hstep⟩ :=
      exists_criticalLevel_chain hf hδpos hgap p hp_inj hp
    have hval_lo : ∀ v ∈ V, v < c → v < c - ε := fun v hv hvc => by
      linarith [hδb v hv hvc]
    have ht' : c - ε ∉ V := fun h => by
      linarith [hval_lo _ h (by linarith)]
    have hcard' : (V.filter (· < c - ε)).card = n := by
      have h1 : V.filter (· < c - ε) = Vb := by
        ext v
        simp only [hVbdef, Finset.mem_filter]
        constructor
        · rintro ⟨hv, h⟩
          exact ⟨hv, by linarith⟩
        · rintro ⟨hv, h⟩
          exact ⟨hv, hval_lo v hv h⟩
      have h2 : V.filter (· < t) = insert c Vb := by
        ext v
        simp only [hVbdef, Finset.mem_filter, Finset.mem_insert]
        constructor
        · rintro ⟨hv, h⟩
          rcases lt_trichotomy v c with h' | rfl | h'
          · exact Or.inr ⟨hv, h'⟩
          · exact Or.inl rfl
          · exact absurd h (not_lt.2 (le_of_lt (habove v hv h')))
        · rintro (rfl | ⟨hv, h⟩)
          · exact Finset.mem_filter.1 hcV
          · exact ⟨hv, h.trans hct⟩
      have h3 : c ∉ Vb := fun h => lt_irrefl c (Finset.mem_filter.1 h).2
      rw [h2, Finset.card_insert_of_notMem h3] at hcard
      rw [h1]
      omega
    obtain ⟨hfin0, hle0⟩ := ih (c - ε) ht' hcard'
    have hY0' : HasFiniteRelHomology (Y 0) ∅ := hY0 ▸ hfin0
    let d : ℕ → ℕ := fun l => if h : l < L.card then morseIndex I f (p ⟨l, h⟩) else 0
    obtain ⟨hfinm, hlem⟩ := step_chain Y hY d L.card
      (fun i hi => by simpa [d, hi] using hstep ⟨i, hi⟩) hY0' L.card le_rfl
    obtain ⟨hfinc, hlec⟩ := step_acyclic hYm hfinm hac
    have hreg : IsAcyclicPair {x | f x ≤ t} {x | f x ≤ c + ε} :=
      isAcyclicPair_sublevel_of_noCritical hf.smooth (fun x hx1 _ hx => by
        have hv := Finset.mem_image_of_mem f ((hCr x).2 hx)
        have := habove _ hv (by linarith)
        linarith)
    have hsub : {x | f x ≤ c + ε} ⊆ {x | f x ≤ t} := fun x (hx : f x ≤ c + ε) =>
      (by linarith : f x ≤ t)
    obtain ⟨hfint, hlet⟩ := step_acyclic hsub hfinc hreg
    refine ⟨hfint, fun k => ?_⟩
    -- the handle contributions
    have hsum : ∑ l ∈ Finset.range L.card, (if d l ≤ k then (-1 : ℤ) ^ (k - d l) else 0) =
        ∑ j ∈ Finset.range (k + 1),
          (-1 : ℤ) ^ (k - j) * ((L.filter (fun x => morseIndex I f x = j)).card : ℤ) := by
      rw [← sum_handle_eq L (morseIndex I f) k, ← Fin.sum_univ_eq_sum_range]
      simp only [d, Fin.is_lt, dite_true]
      rw [← Finset.sum_coe_sort L]
      exact Fintype.sum_equiv L.equivFin.symm _ _ (fun _ => rfl)
    -- counting critical points below `t`
    have hcount : ∀ j, (Cr.filter (fun x => f x ≤ t ∧ morseIndex I f x = j)).card =
        (Cr.filter (fun x => f x ≤ c - ε ∧ morseIndex I f x = j)).card +
          (L.filter (fun x => morseIndex I f x = j)).card := by
      intro j
      rw [← Finset.card_union_of_disjoint]
      · congr 1
        ext x
        simp only [hLdef, Finset.mem_filter, Finset.mem_union]
        constructor
        · rintro ⟨hx, hxt, hxj⟩
          have hv : f x ∈ V := Finset.mem_image_of_mem f hx
          rcases lt_trichotomy (f x) c with h | h | h
          · exact Or.inl ⟨hx, le_of_lt (hval_lo _ hv h), hxj⟩
          · exact Or.inr ⟨⟨hx, h⟩, hxj⟩
          · exact absurd hxt (not_le.2 (habove _ hv h))
        · rintro (⟨hx, hxc, hxj⟩ | ⟨⟨hx, hxc⟩, hxj⟩)
          · exact ⟨hx, by linarith, hxj⟩
          · exact ⟨hx, by linarith, hxj⟩
      · rw [Finset.disjoint_left]
        intro x hx1 hx2
        have h1 := (Finset.mem_filter.1 hx1).2.1
        have h2 := (Finset.mem_filter.1 (Finset.mem_filter.1 hx2).1).2
        linarith
    have hY0eq : relAltSum (Y 0) ∅ k = relAltSum {x | f x ≤ c - ε} ∅ k := by rw [hY0]
    calc relAltSum {x | f x ≤ t} ∅ k
        ≤ relAltSum (Y 0) ∅ k + ∑ l ∈ Finset.range L.card,
            (if d l ≤ k then (-1 : ℤ) ^ (k - d l) else 0) :=
          (hlet k).trans ((hlec k).trans (hlem k))
      _ ≤ (∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) *
            ((Cr.filter (fun x => f x ≤ c - ε ∧ morseIndex I f x = j)).card : ℤ)) +
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ (k - j) * ((L.filter (fun x => morseIndex I f x = j)).card : ℤ) := by
          rw [hY0eq, hsum]
          linarith [hle0 k]
      _ = ∑ j ∈ Finset.range (k + 1), (-1 : ℤ) ^ (k - j) *
            ((Cr.filter (fun x => f x ≤ t ∧ morseIndex I f x = j)).card : ℤ) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [hcount j, Nat.cast_add, mul_add]

end Proof

/-- **Morse inequalities.** Let $M$ be a compact Hausdorff smooth manifold without boundary,
modelled on a finite-dimensional real normed space, and let $f : M \to \mathbb{R}$ be a Morse
function: $f$ is $C^\infty$, has finitely many critical points, and the Hessian of $f$ at each
critical point, computed in the preferred chart, is a nondegenerate bilinear form. The Morse index
of a critical point is the largest dimension of a subspace on which this Hessian is negative
definite. For $j \in \mathbb{N}$ let $c_j$ be the number of critical points of $f$ of Morse index
$j$, and let $b_j$ be the dimension of the singular homology $H_j(M; \mathbb{R})$ (taken to be $0$
if infinite). Then for every $k \in \mathbb{N}$,

$$\sum_{j=0}^{k} (-1)^{k-j} b_j \le \sum_{j=0}^{k} (-1)^{k-j} c_j.$$

Source: M. Morse, The Calculus of Variations in the Large, AMS Colloq. Publ. 18 (1934). Listed as
§40 in O. Knill, Some Fundamental Theorems in Mathematics
(https://people.math.harvard.edu/~knill/graphgeometry/papers/fundamental.pdf). Via
leanprover/lean-eval@38361be, problem `morse_inequality`. -/
theorem morse_inequality
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
    {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    [CompactSpace M] [T2Space M] (f : M → ℝ) (_hf : IsMorseFunction I f) (k : ℕ) :
    alternatingPartialSum (bettiNumber M) k ≤
      alternatingPartialSum (morseCount I f) k := by
  classical
  obtain ⟨B, hB⟩ := (isCompact_range _hf.smooth.continuous).bddAbove
  set Cr := _hf.critical_finite.toFinset with hCrdef
  have hCr : ∀ x, x ∈ Cr ↔ IsCriticalPoint I f x := fun x => Set.Finite.mem_toFinset _
  have ht : B + 1 ∉ Cr.image f := fun h => by
    obtain ⟨x, _, hx⟩ := Finset.mem_image.1 h
    linarith [hB ⟨x, rfl⟩]
  obtain ⟨_, hle⟩ := sublevel_bound f _hf Cr hCr _ (B + 1) ht rfl
  have huniv : {x | f x ≤ B + 1} = Set.univ :=
    Set.eq_univ_of_forall fun x => by
      change f x ≤ B + 1
      linarith [hB ⟨x, rfl⟩]
  have h := hle k
  rw [huniv, _root_.MathlibExt.Geometry.Manifold.MorseInequalities.relAltSum_univ_empty] at h
  unfold alternatingPartialSum
  convert h using 4 with j _
  unfold morseCount
  rw [← Set.ncard_coe_finset]
  congr 1
  ext x
  simp only [Finset.coe_filter, Set.mem_ofPred_eq, hCr]
  exact ⟨fun hx => ⟨hx.1, by linarith [hB ⟨x, rfl⟩], hx.2⟩, fun hx => ⟨hx.1, hx.2.2⟩⟩

end MorseInequalities
end Geometry

end MathlibExt.Geometry.MorseInequalitiesWanted
