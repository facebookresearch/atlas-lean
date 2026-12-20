/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`LeanEval/Combinatorics/ImprovedBoundsSunflowerLemma.lean` (the definitions `Set.IsSunflower`
and `Set.IsSystem` and the statement of `theorem_1_4`):
Copyright (c) 2026 Justus Springer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justus Springer

Source: leanprover/lean-eval, commit 38361be884302c7edce1908c4aef8296eb2cb27e, problem
`annals_improved_bounds_sunflower_lemma`. The benchmark credits
ImperialCollegeLondon/AnnalsChallenge (v1.0.0, e32eb14),
`AnnalsChallenge/AnnalsOfMathematics/2021-194-3-ImprovedBoundsSunflowerLemma.lean`.
The definitions and the statement are unchanged from
`WantedExt/Combinatorics/ImprovedBoundsSunflowerLemmaWanted.lean`; the proofs are new.
-/

module

public import MathlibExt.Combinatorics.SetFamily.ImprovedSunflowerBound
public import MathlibExt.Combinatorics.SetFamily.SunflowerLemma
import MathlibExt.Combinatorics.SetFamily.SpreadDisjointMembers
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Improved bounds for the sunflower lemma

A family of more than `(128 r (⌊log₂ w⌋ + 1)) ^ w` sets, each with at most `w` elements, contains
a sunflower with `r` petals (`SunflowerLemma.exists_isDeltaSystem_of_log_pow_lt_card`). With the
numerical comparison `uniformThreshold_lt_lowerBound` this proves Theorem 1.4 of Alweiss, Lovett,
Wu and Zhang (`ImprovedBoundsSunflowerLemma.theorem_1_4`) with the coefficient `2 ^ 14`.

## Proof

Choose `K` maximising `#{A ∈ F | K ⊆ A} · κ ^ |K|` with `κ = 128 r (⌊log₂ w⌋ + 1)`. Then
`|K| < w`, the link `{A \ K | K ⊆ A ∈ F}` has more than `κ` members, and maximality makes it
relatively `κ`-spread; dropping the empty petal costs a factor `2`, so the nonempty petals are
relatively `κ / 2`-spread. `SetFamily.exists_pairwiseDisjoint_of_isRelSpread` gives `r` pairwise
disjoint petals, and adding `K` back gives a sunflower with kernel `K`. A family over an infinite
ground type is first moved to the finite union of its members.

## References

* R. Alweiss, S. Lovett, K. Wu and J. Zhang, *Improved bounds for the sunflower lemma*, Ann. of
  Math. 194 (2021), arXiv:1908.08483v3, Theorem 1.4, §1.2 (spread links) and Lemma 1.8.
* T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021) 112367,
  arXiv:2009.09327v2, Theorem 1 (the bound `(C r log w) ^ w`).
-/

open Finset

namespace MathlibExt.Combinatorics.SetFamily.SunflowerLemma

variable {α : Type*} [Finite α] [DecidableEq α]

/-- The spread link: for a family of more than `κ ^ w` sets of size at most `w`, a set `K` that
maximises `#{A ∈ F | K ⊆ A} * κ ^ #K`. -/
private lemma exists_link (F : Finset (Finset α)) {w κ : ℕ} (hκ : 1 ≤ κ)
    (hF : ∀ A ∈ F, #A ≤ w) (hcard : κ ^ w < #F) :
    ∃ K : Finset α, #K < w ∧ κ ^ (w - #K) < #(F.filter (K ⊆ ·)) ∧
      ∀ T, Disjoint T K → #(F.filter (K ∪ T ⊆ ·)) * κ ^ #T ≤ #(F.filter (K ⊆ ·)) := by
  have := Fintype.ofFinite α
  obtain ⟨K, -, hK⟩ := exists_max_image (univ : Finset (Finset α))
    (fun S => #(F.filter (S ⊆ ·)) * κ ^ #S) univ_nonempty
  have hκpos : 0 < κ := hκ
  have hge : #F ≤ #(F.filter (K ⊆ ·)) * κ ^ #K := by
    simpa using hK ∅ (mem_univ _)
  have hKw : #K < w := by
    by_contra hwK
    push Not at hwK
    have hsub : F.filter (K ⊆ ·) ⊆ {K} := by
      intro A hA
      obtain ⟨hAF, hKA⟩ := mem_filter.1 hA
      rw [mem_singleton]
      exact (eq_of_subset_of_card_le hKA ((hF A hAF).trans hwK)).symm
    rcases (card_le_one_iff_subset_singleton.2 ⟨K, hsub⟩).lt_or_eq with h | h
    · rw [Nat.lt_one_iff.1 h, zero_mul] at hge
      omega
    · obtain ⟨A, hA⟩ := card_pos.1 (by omega : 0 < #(F.filter (K ⊆ ·)))
      have hAK := mem_singleton.1 (hsub hA)
      obtain ⟨hAF, -⟩ := mem_filter.1 hA
      have hKw : #K = w := le_antisymm (hAK ▸ hF A hAF) hwK
      rw [h, one_mul, hKw] at hge
      omega
  refine ⟨K, hKw, ?_, fun T hT => ?_⟩
  · have h1 : κ ^ (w - #K) * κ ^ #K = κ ^ w := by rw [← pow_add]; congr 1; omega
    have h2 : κ ^ (w - #K) * κ ^ #K < #(F.filter (K ⊆ ·)) * κ ^ #K := by omega
    exact Nat.lt_of_mul_lt_mul_right h2
  · have h := hK (K ∪ T) (mem_univ _)
    rw [card_union_of_disjoint hT.symm, pow_add, ← mul_assoc] at h
    exact Nat.le_of_mul_le_mul_right (by simpa [mul_right_comm] using h) (pow_pos hκpos _)

/-- The case of a finite ground type of `exists_isDeltaSystem_of_log_pow_lt_card`. -/
private lemma exists_isDeltaSystem_of_finite (r w : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, #A ≤ w) (hcard : (128 * r * (Nat.log 2 w + 1)) ^ w < #F) :
    ∃ S ⊆ F, #S = r ∧ IsDeltaSystem S := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · exact ⟨∅, empty_subset _, rfl, ∅, by simp⟩
  set κ := 128 * r * (Nat.log 2 w + 1) with hκdef
  have hκ : 128 ≤ κ := by
    rw [hκdef]
    nlinarith [Nat.zero_le (Nat.log 2 w)]
  obtain ⟨K, hKw, hlink, hspread⟩ := exists_link F (by omega : 1 ≤ κ) hF hcard
  set L := F.filter (K ⊆ ·) with hLdef
  -- the nonempty petals of the link
  set H := (L.image (· \ K)).filter (·.Nonempty) with hHdef
  have hinj : Set.InjOn (· \ K) (L : Set (Finset α)) := by
    intro A hA B hB h
    have hKA := (mem_filter.1 (mem_coe.1 hA)).2
    have hKB := (mem_filter.1 (mem_coe.1 hB)).2
    simp only at h
    rw [← sdiff_union_of_subset hKA, h, sdiff_union_of_subset hKB]
  have hL2 : 2 ≤ #L := by
    have : κ ≤ κ ^ (w - #K) := Nat.le_self_pow (by omega) κ
    omega
  have hHL : #L ≤ #H + 1 := by
    have h1 : #(L.image (· \ K)) = #L := card_image_of_injOn hinj
    have h2 : #H + #((L.image (· \ K)).filter fun P => ¬ P.Nonempty) = #(L.image (· \ K)) :=
      card_filter_add_card_filter_not _
    have h3 : #((L.image (· \ K)).filter fun P => ¬ P.Nonempty) ≤ 1 := by
      refine card_le_one.2 fun P hP Q hQ => ?_
      rw [not_nonempty_iff_eq_empty.1 (mem_filter.1 hP).2,
        not_nonempty_iff_eq_empty.1 (mem_filter.1 hQ).2]
    omega
  have hmemH : ∀ P ∈ H, P.Nonempty ∧ ∃ A ∈ F, K ⊆ A ∧ P = A \ K := by
    intro P hP
    obtain ⟨hP1, hP2⟩ := mem_filter.1 hP
    obtain ⟨A, hA, rfl⟩ := mem_image.1 hP1
    exact ⟨hP2, A, (mem_filter.1 hA).1, (mem_filter.1 hA).2, rfl⟩
  have hκ' : (1 : ℝ) < κ / 2 := by
    have : (128 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  -- the link is relatively `κ / 2`-spread
  have hrel : SetFamily.IsRelSpread H.val ⟨κ / 2, hκ'⟩ := by
    intro S
    simp only
    rw [Multiset.countP_eq_card_filter, ← filter_val, card_val, card_val]
    rcases S.eq_empty_or_nonempty with rfl | hS
    · simp
    have hHpos : (0 : ℝ) < #H := by
      have : 1 ≤ #H := by omega
      exact_mod_cast this
    have hcount : #(H.filter (S ⊆ ·)) * κ ^ #S ≤ #L := by
      by_cases hSK : Disjoint S K
      · refine le_trans (Nat.mul_le_mul_right _ ?_) (hspread S hSK)
        refine card_le_card_of_injOn (· ∪ K) (fun P hP => ?_) (fun P hP Q hQ h => ?_)
        · obtain ⟨hPH, hSP⟩ := mem_filter.1 (mem_coe.1 hP)
          obtain ⟨-, A, hA, hKA, rfl⟩ := hmemH P hPH
          simp only [mem_coe, mem_filter, sdiff_union_of_subset hKA]
          exact ⟨hA, union_subset hKA (hSP.trans sdiff_subset)⟩
        · obtain ⟨-, A, -, -, rfl⟩ := hmemH P (mem_filter.1 (mem_coe.1 hP)).1
          obtain ⟨-, B, -, -, rfl⟩ := hmemH Q (mem_filter.1 (mem_coe.1 hQ)).1
          simpa [union_sdiff_right, Finset.sdiff_idem] using congrArg (· \ K) h
      · have : H.filter (S ⊆ ·) = ∅ := by
          refine filter_eq_empty_iff.2 fun P hP hSP => hSK ?_
          obtain ⟨-, A, -, -, rfl⟩ := hmemH P hP
          exact disjoint_of_subset_left hSP sdiff_disjoint
        simp [this]
    have h1 : (#(H.filter (S ⊆ ·)) : ℝ) * κ ^ #S ≤ 2 * #H := by
      exact_mod_cast hcount.trans (by omega)
    have hκpos : (0 : ℝ) < κ := by
      have : (128 : ℝ) ≤ κ := by exact_mod_cast hκ
      linarith
    have h2 : (2 : ℝ) ≤ 2 ^ #S := by
      calc (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ #S := pow_le_pow_right₀ (by norm_num) (card_pos.2 hS)
    have h3 : (#(H.filter (S ⊆ ·)) : ℝ) * κ ^ #S ≤ 2 ^ #S * #H :=
      h1.trans (mul_le_mul_of_nonneg_right h2 hHpos.le)
    rw [inv_div, div_pow, div_mul_eq_mul_div, le_div_iff₀ (pow_pos hκpos _)]
    convert h3 using 5
  have hℓ : ∀ P ∈ H.val, #P ≤ w - #K := by
    intro P hP
    obtain ⟨-, A, hA, hKA, rfl⟩ := hmemH P hP
    rw [card_sdiff_of_subset hKA]
    have := hF A hA
    omega
  have hlog : 64 * (r : ℝ) * (Nat.log 2 (w - #K) + 1) ≤ ((⟨κ / 2, hκ'⟩ : Set.Ioi (1 : ℝ)) : ℝ) := by
    simp only [hκdef]
    have : Nat.log 2 (w - #K) ≤ Nat.log 2 w := Nat.log_mono_right (Nat.sub_le _ _)
    have : (Nat.log 2 (w - #K) : ℝ) ≤ Nat.log 2 w := by exact_mod_cast this
    push_cast
    nlinarith
  have hH0 : H.val ≠ 0 := by
    rw [Ne, val_eq_zero, ← Ne, ← nonempty_iff_ne_empty, ← card_pos]
    omega
  obtain ⟨G, hG, hGH, hGdisj⟩ := SetFamily.exists_pairwiseDisjoint_of_isRelSpread hH0
    (fun P hP => (hmemH P hP).1) hℓ hrel hlog
  have hGinj : Set.InjOn (· ∪ K) (G : Set (Finset α)) := by
    intro P hP Q hQ h
    obtain ⟨-, A, -, -, rfl⟩ := hmemH P (hGH P hP)
    obtain ⟨-, B, -, -, rfl⟩ := hmemH Q (hGH Q hQ)
    simpa [union_sdiff_right, Finset.sdiff_idem] using congrArg (· \ K) h
  refine ⟨G.image (· ∪ K), fun A hA => ?_, by rw [card_image_of_injOn hGinj, hG], K, ?_⟩
  · obtain ⟨P, hP, rfl⟩ := mem_image.1 hA
    obtain ⟨-, B, hB, hKB, rfl⟩ := hmemH P (hGH P hP)
    rwa [sdiff_union_of_subset hKB]
  · intro A hA B hB hAB
    obtain ⟨P, hP, rfl⟩ := mem_image.1 hA
    obtain ⟨Q, hQ, rfl⟩ := mem_image.1 hB
    have hPQ : P ≠ Q := fun h => hAB (h ▸ rfl)
    have hd : Disjoint P Q := hGdisj (mem_coe.2 hP) (mem_coe.2 hQ) hPQ
    have : (P ∪ K) ∩ (Q ∪ K) = P ∩ Q ∪ K := by
      ext x
      simp only [mem_inter, mem_union]
      tauto
    rw [this, disjoint_iff_inter_eq_empty.1 hd, empty_union]

omit [Finite α] in
/-- **A sunflower bound of order `(r log w) ^ w`.** Let `F` be a finite family of finite sets,
each with at most `w` elements. If `F` has more than
`(128 r (⌊log₂ w⌋ + 1)) ^ w` members, then `F` contains a sunflower with `r` petals: a subfamily
`S ⊆ F` with `|S| = r` whose pairwise intersections are all equal.

The bound has the form of T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete
Math. 344 (2021), Theorem 1, which concerns sets of size exactly `w`. -/
public theorem exists_isDeltaSystem_of_log_pow_lt_card (r w : ℕ) (F : Finset (Finset α))
    (hF : ∀ A ∈ F, #A ≤ w) (hcard : (128 * r * (Nat.log 2 w + 1)) ^ w < #F) :
    ∃ S ⊆ F, #S = r ∧ IsDeltaSystem S := by
  set U := F.biUnion id
  let e : Finset U ↪ Finset α := ⟨fun B => B.map (Function.Embedding.subtype _),
    Finset.map_injective _⟩
  set F' : Finset (Finset U) := univ.filter fun B => e B ∈ F
  have hmap : F'.map e = F := by
    ext A
    simp only [mem_map, F', mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨B, hB, rfl⟩
      exact hB
    · intro hA
      have h : e (A.subtype (· ∈ U)) = A := by
        simp only [e, Function.Embedding.coeFn_mk]
        rw [subtype_map_of_mem (s := A) (p := fun x => x ∈ U) fun x hx =>
          mem_biUnion.2 ⟨A, hA, hx⟩]
      exact ⟨_, by rw [h]; exact hA, h⟩
  have hF' : ∀ B ∈ F', #B ≤ w := fun B hB => by
    have := hF (e B) (mem_filter.1 hB).2
    simpa [e] using this
  have hcard' : (128 * r * (Nat.log 2 w + 1)) ^ w < #F' := by
    rwa [← card_map e, hmap]
  obtain ⟨S', hS'F, hS', Y, hY⟩ := exists_isDeltaSystem_of_finite r w F' hF' hcard'
  refine ⟨S'.map e, ?_, by rw [card_map, hS'], Y.map (Function.Embedding.subtype _), ?_⟩
  · rw [← hmap]
    exact map_subset_map.2 hS'F
  · intro A hA B hB hAB
    obtain ⟨A', hA', rfl⟩ := mem_map.1 hA
    obtain ⟨B', hB', rfl⟩ := mem_map.1 hB
    have hne : A' ≠ B' := fun h => hAB (h ▸ rfl)
    simp only [e, Function.Embedding.coeFn_mk]
    rw [← map_inter, hY A' hA' B' hB' hne]

end MathlibExt.Combinatorics.SetFamily.SunflowerLemma

namespace MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted

@[expose] public section

namespace Set

variable {X : Type*}

/-- **Sunflower.** Let $r \in \mathbb{N}$ and let $S$ be a family of subsets of a type $X$. Then
$S$ is an $r$-sunflower if $S$ has exactly $r$ members (its cardinality is taken to be $0$ when
$S$ is infinite) and any two distinct members $A \ne B$ of $S$ satisfy $A \cap B = \bigcap S$,
the intersection of all members of $S$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Math 194 (3), 2021, Definition 1.1. -/
def IsSunflower (r : ℕ) (S : Set (Set X)) : Prop :=
  S.ncard = r ∧ S.Pairwise (fun A B ↦ A ∩ B = ⋂₀ S)

/-- **Bounded-size set systems.** Let $w \in \mathbb{N}$ and let $\mathcal{F}$ be a family of
subsets of a type $X$. Then $\mathcal{F}$ is a $w$-set system if every member $A \in \mathcal{F}$
has at most $w$ elements, where the size of an infinite set is taken to be $0$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
Annals of Math 194 (3), 2021, second sentence of the introduction. -/
def IsSystem (w : ℕ) (ℱ : Set (Set X)) : Prop := ∀ A ∈ ℱ, A.ncard ≤ w

end Set

end

namespace ImprovedBoundsSunflowerLemma

open MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemma (lowerBound)

universe u

/-- For `r ≥ 2` and `w ≥ 1`, the explicit base `128 r (⌊log₂ w⌋ + 1)` is at most the base
`2 ^ 10 r log₂ (w r)` of the uniform threshold in `ImprovedSunflowerBound`. -/
private lemma base_le {r w : ℕ} (hr : 2 ≤ r) (hw : 1 ≤ w) :
    ((128 * r * (Nat.log 2 w + 1) : ℕ) : ℝ) ≤ 2 ^ 10 * r * Real.logb 2 ((w : ℝ) * r) := by
  have hr' : (2 : ℝ) ≤ r := by exact_mod_cast hr
  have hw' : (1 : ℝ) ≤ w := by exact_mod_cast hw
  have h1 : (Nat.log 2 w : ℝ) ≤ Real.logb 2 w := by exact_mod_cast Real.natLog_le_logb w 2
  have h2 : 1 ≤ Real.logb 2 r := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos hr'
  have h3 : 0 ≤ Real.logb 2 w := Real.logb_nonneg one_lt_two hw'
  rw [Real.logb_mul (by positivity) (by positivity)]
  push_cast
  nlinarith

/--
**Alweiss–Lovett–Wu–Zhang sunflower bound.** There is an absolute real constant $c$ with the
following property. For all natural numbers
$r\ge3$ and $w\ge2$, let $X$ be a finite ground set and $\mathcal F$ a family of distinct
subsets of $X$, each of size at most $w$. If

$$|\mathcal F| \ge \bigl(c r^3 \log_{1.9} w\,\log_{1.9}(\log_{1.9} w)\bigr)^w,$$

then there is a subfamily $S\subseteq\mathcal F$ of exactly $r$ members such that any two
distinct members of $S$ intersect in $\bigcap S$. Here $\log_b x=\ln(x)/\ln(b)$ on positive
arguments; the base $1.9$ makes the iterated logarithm positive even at $w=2$.

Source: R. Alweiss, S. Lovett, K. Wu, and J. Zhang, *Improved bounds for the sunflower lemma*,
[arXiv:1908.08483v3](https://arxiv.org/abs/1908.08483v3), p. 2, Theorem 1.4 and the paragraph
after it. The coefficient is not specified there. Adapted from the AnnalsChallenge statement
via lean-eval, problem `annals_improved_bounds_sunflower_lemma`, with its unspecified
coefficient bound inside the proposition rather than named separately.
-/
public theorem theorem_1_4 :
    ∃ c : ℝ, ∀ (r w : ℕ), 3 ≤ r → 2 ≤ w → ∀ (X : Type u) [Finite X] (ℱ : Set (Set X)),
      Set.IsSystem w ℱ → lowerBound r c w ≤ ℱ.ncard → ∃ S ⊆ ℱ, Set.IsSunflower r S := by
  refine ⟨MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemma.C,
    fun r w hr hw X _ ℱ hsys hcard => ?_⟩
  classical
  have : Fintype X := Fintype.ofFinite X
  have hfin : ℱ.Finite := Set.toFinite ℱ
  set F : Finset (Finset X) := hfin.toFinset.image (fun s : Set X => s.toFinset) with hFdef
  have hinj : Set.InjOn (fun s : Set X => s.toFinset) (hfin.toFinset : Set (Set X)) :=
    fun a _ b _ h => Set.toFinset_inj.1 h
  have hFcard : #F = ℱ.ncard := by
    rw [card_image_of_injOn hinj, Set.ncard_eq_toFinset_card ℱ hfin]
  have hFw : ∀ A ∈ F, #A ≤ w := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hA
    rw [← Set.ncard_eq_toFinset_card']
    exact hsys s (hfin.mem_toFinset.1 hs)
  have hlt : (128 * r * (Nat.log 2 w + 1)) ^ w < #F := by
    have h1 := MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemma.uniformThreshold_lt_lowerBound
      hr hw
    have h2 : ((128 * r * (Nat.log 2 w + 1) : ℕ) : ℝ) ^ w ≤
        (2 ^ 10 * r * Real.logb 2 ((w : ℝ) * r)) ^ w :=
      pow_le_pow_left₀ (by positivity) (base_le (by omega) (by omega)) w
    have h3 : (((128 * r * (Nat.log 2 w + 1)) ^ w : ℕ) : ℝ) < (#F : ℝ) := by
      rw [hFcard, Nat.cast_pow]
      linarith
    exact_mod_cast h3
  obtain ⟨S, hSF, hScard, Y, hY⟩ :=
    MathlibExt.Combinatorics.SetFamily.SunflowerLemma.exists_isDeltaSystem_of_log_pow_lt_card
      r w F hFw hlt
  have hS2 : 1 < #S := by omega
  have hInter : ⋂₀ ((S.image fun A : Finset X => (A : Set X)) : Set (Set X)) = (Y : Set X) := by
    ext x
    simp only [Set.mem_sInter, coe_image, Set.mem_image, mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hx
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 hS2
      rw [← hY A hA B hB hAB]
      exact mem_inter.2 ⟨hx A hA, hx B hB⟩
    · intro hx A hA
      obtain ⟨B, hB, hBA⟩ := exists_mem_ne hS2 A
      rw [← hY A hA B hB hBA.symm] at hx
      exact (mem_inter.1 hx).1
  refine ⟨(S.image fun A : Finset X => (A : Set X) : Set (Set X)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (hSF hA)
    rw [Set.coe_toFinset]
    exact hfin.mem_toFinset.1 hs
  · rw [Set.ncard_coe_finset, card_image_of_injective _ coe_injective, hScard]
  · intro a ha b hb hab
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    have hAB : A ≠ B := fun h => hab (h ▸ rfl)
    rw [hInter, ← coe_inter, hY A hA B hB hAB]

/-- For `r ≥ 2` and `ℓ ≥ 2`, the explicit base `128 r (⌊log₂ ℓ⌋ + 1)` is less than
`640 r log ℓ` (natural logarithm). -/
private lemma base_lt_log {r ℓ : ℕ} (hr : 2 ≤ r) (hℓ : 2 ≤ ℓ) :
    ((128 * r * (Nat.log 2 ℓ + 1) : ℕ) : ℝ) < 640 * r * Real.log ℓ := by
  have hr' : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
  have hℓ' : (2 : ℝ) ≤ ℓ := by exact_mod_cast hℓ
  have h1 : (Nat.log 2 ℓ : ℝ) ≤ Real.logb 2 ℓ := by exact_mod_cast Real.natLog_le_logb ℓ 2
  have h2 : 1 ≤ Real.logb 2 ℓ := by
    rw [← Real.logb_self_eq_one one_lt_two]
    exact Real.logb_le_logb_of_le one_lt_two two_pos hℓ'
  have hlog2 : (1 / 2 : ℝ) ≤ Real.log 2 := by
    have h := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos (by linarith)
  have h3 : Real.logb 2 ℓ ≤ 2 * Real.log ℓ := by
    rw [Real.logb, div_le_iff₀ (Real.log_pos one_lt_two)]
    nlinarith
  have h4 : (Nat.log 2 ℓ : ℝ) + 1 < 5 * Real.log ℓ := by linarith
  have h5 := mul_lt_mul_of_pos_left h4 (by positivity : (0 : ℝ) < 128 * r)
  push_cast
  calc (128 : ℝ) * r * ((Nat.log 2 ℓ : ℝ) + 1) < 128 * r * (5 * Real.log ℓ) := h5
    _ = 640 * r * Real.log ℓ := by ring

/--
**Bell–Chueluecha–Warnke sunflower bound.** There is an absolute real constant `C` with the
following property. For all natural numbers `r ≥ 2` and `ℓ ≥ 2`, every family `ℱ` of distinct
subsets of a type `X`, each with exactly `ℓ` elements, with at least `(C r log ℓ) ^ ℓ` members
(natural logarithm) contains an `r`-sunflower (`Set.IsSunflower`): a subfamily `S ⊆ ℱ` with
exactly `r` members whose pairwise intersections all equal `⋂₀ S`. An infinite family has
`ncard` zero and so never meets the size bound.

The constant `C = 640` works. This is a corollary of the explicit bound
`SunflowerLemma.exists_isDeltaSystem_of_log_pow_lt_card`, which applies to families of more than
`(128 r (⌊log₂ ℓ⌋ + 1)) ^ ℓ` sets of size at most `ℓ`.

Source: T. Bell, S. Chueluecha and L. Warnke, *Note on sunflowers*, Discrete Math. 344 (2021)
112367, arXiv:2009.09327v2, Theorem 1, which bounds by `(C p log k) ^ k` the number of distinct
`k`-element sets needed to force a sunflower with `p` petals, for all integers `p, k ≥ 2`.
-/
public theorem exists_isSunflower_of_log_pow_le_ncard :
    ∃ C : ℝ, ∀ (r ℓ : ℕ), 2 ≤ r → 2 ≤ ℓ → ∀ (X : Type u) (ℱ : Set (Set X)),
      (∀ A ∈ ℱ, A.ncard = ℓ) → (C * r * Real.log ℓ) ^ ℓ ≤ ℱ.ncard →
        ∃ S ⊆ ℱ, Set.IsSunflower r S := by
  refine ⟨640, fun r ℓ hr hℓ X ℱ hunif hcard => ?_⟩
  classical
  have hℓ' : (1 : ℝ) < ℓ := by exact_mod_cast (by omega : 1 < ℓ)
  have hlogℓ : 0 < Real.log ℓ := Real.log_pos hℓ'
  have hpos : 0 < ℱ.ncard := by
    have h : (0 : ℝ) < (640 * r * Real.log ℓ) ^ ℓ := by
      have : (0 : ℝ) < r := by exact_mod_cast (by omega : 0 < r)
      positivity
    exact_mod_cast h.trans_le hcard
  have hfin : ℱ.Finite := Set.finite_of_ncard_pos hpos
  have hmemfin : ∀ A ∈ ℱ, A.Finite := fun A hA =>
    Set.finite_of_ncard_pos (by rw [hunif A hA]; omega)
  let g : Set X → Finset X := fun s => if h : s.Finite then h.toFinset else ∅
  have hg : ∀ s ∈ ℱ, ((g s : Finset X) : Set X) = s := by
    intro s hs
    simp [g, hmemfin s hs]
  have hgcard : ∀ s ∈ ℱ, (g s).card = s.ncard := by
    intro s hs
    simp only [g, hmemfin s hs, dite_true]
    exact (Set.ncard_eq_toFinset_card s (hmemfin s hs)).symm
  set F : Finset (Finset X) := hfin.toFinset.image g with hFdef
  have hinj : Set.InjOn g (hfin.toFinset : Set (Set X)) := by
    intro a ha b hb h
    rw [← hg a (hfin.mem_toFinset.1 ha), ← hg b (hfin.mem_toFinset.1 hb), h]
  have hFcard : #F = ℱ.ncard := by
    rw [card_image_of_injOn hinj, Set.ncard_eq_toFinset_card ℱ hfin]
  have hFw : ∀ A ∈ F, #A ≤ ℓ := by
    intro A hA
    obtain ⟨s, hs, rfl⟩ := mem_image.1 hA
    have hs' := hfin.mem_toFinset.1 hs
    rw [hgcard s hs', hunif s hs']
  have hlt : (128 * r * (Nat.log 2 ℓ + 1)) ^ ℓ < #F := by
    have h1 : (((128 * r * (Nat.log 2 ℓ + 1) : ℕ) : ℝ)) ^ ℓ < (640 * r * Real.log ℓ) ^ ℓ :=
      pow_lt_pow_left₀ (base_lt_log hr hℓ) (by positivity) (by omega)
    have h2 : (((128 * r * (Nat.log 2 ℓ + 1)) ^ ℓ : ℕ) : ℝ) < (#F : ℝ) := by
      rw [hFcard, Nat.cast_pow]
      linarith
    exact_mod_cast h2
  obtain ⟨S, hSF, hScard, Y, hY⟩ :=
    MathlibExt.Combinatorics.SetFamily.SunflowerLemma.exists_isDeltaSystem_of_log_pow_lt_card
      r ℓ F hFw hlt
  have hS2 : 1 < #S := by omega
  have hInter : ⋂₀ ((S.image fun A : Finset X => (A : Set X)) : Set (Set X)) = (Y : Set X) := by
    ext x
    simp only [Set.mem_sInter, coe_image, Set.mem_image, mem_coe, forall_exists_index, and_imp,
      forall_apply_eq_imp_iff₂]
    constructor
    · intro hx
      obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.1 hS2
      rw [← hY A hA B hB hAB]
      exact mem_inter.2 ⟨hx A hA, hx B hB⟩
    · intro hx A hA
      obtain ⟨B, hB, hBA⟩ := exists_mem_ne hS2 A
      rw [← hY A hA B hB hBA.symm] at hx
      exact (mem_inter.1 hx).1
  refine ⟨(S.image fun A : Finset X => (A : Set X) : Set (Set X)), ?_, ?_, ?_⟩
  · intro t ht
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 ht)
    obtain ⟨s, hs, rfl⟩ := mem_image.1 (hSF hA)
    have hs' := hfin.mem_toFinset.1 hs
    rw [hg s hs']
    exact hs'
  · rw [Set.ncard_coe_finset, card_image_of_injective _ coe_injective, hScard]
  · intro a ha b hb hab
    obtain ⟨A, hA, rfl⟩ := mem_image.1 (mem_coe.1 ha)
    obtain ⟨B, hB, rfl⟩ := mem_image.1 (mem_coe.1 hb)
    have hAB : A ≠ B := fun h => hab (h ▸ rfl)
    rw [hInter, ← coe_inter, hY A hA B hB hAB]

end ImprovedBoundsSunflowerLemma

end MathlibExt.Combinatorics.ImprovedBoundsSunflowerLemmaWanted
