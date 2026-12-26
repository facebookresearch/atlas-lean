/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.GroupWithZero.Units.Fintype
public import Mathlib.Data.Finset.Prod
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Fresh affine trials for recursive root splitting

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, §D.7, Proposition D.7.7 and Lemma D.7.8, pp. 539–541. The book states an expected
polynomial-time root finder for the multiset of polynomial roots. This contribution analyzes the
splitting phase on a supplied distinct-root set; it does not account for gcds, multiplicities, or
bit operations. The quantitative trial and failure bounds are proved here.
-/

namespace MathlibExt.Coding.RecursiveRootSplitting

open Finset

universe u

private abbrev Key (F : Type*) [Field F] := Fˣ × F

/-- **Independent seed for a bounded recursive run.** With trial alphabet $K$, depth zero
needs no draw. At each positive depth the seed consists of a root key and two disjoint child
seeds of the preceding depth. Uniform choice on this finite product gives independent keys,
including those used after an unsuccessful split.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithm D.7.2, p. 540 (random affine retries); the bounded product-seed
representation is used here. -/
@[expose] public def Seed (K : Type u) : ℕ → Type u
  | 0 => PUnit
  | d + 1 => K × Seed K d × Seed K d

public instance {K : Type*} [Fintype K] (d : ℕ) : Fintype (Seed K d) := by
  induction d with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ d ih => exact inferInstanceAs (Fintype (K × Seed K d × Seed K d))

private instance {K : Type*} [Nonempty K] (d : ℕ) : Nonempty (Seed K d) := by
  induction d with
  | zero => exact ⟨PUnit.unit⟩
  | succ d ih => exact inferInstanceAs (Nonempty (K × Seed K d × Seed K d))

variable {F : Type*} [Field F] [DecidableEq F]

private def left (H S : Finset F) (k : Key F) := S.filter fun x ↦ (k.1 : F)*x + k.2 ∈ H
private def right (H S : Finset F) (k : Key F) := S \ left H S k
private abbrev good (H S : Finset F) (k : Key F) := (left H S k).Nonempty ∧ (right H S k).Nonempty

private lemma sep_count [Fintype F] (H S : Finset F) (hs : 1 < S.card) :
    2 * H.card * Hᶜ.card ≤ (univ.filter (good H S)).card := by
  classical
  obtain ⟨x,hx,y,hy,hxy⟩ := one_lt_card.mp hs
  let T := (H ×ˢ Hᶜ) ∪ (Hᶜ ×ˢ H)
  have hdis : Disjoint (H ×ˢ Hᶜ) (Hᶜ ×ˢ H) := disjoint_left.mpr fun z hz hz' ↦
    (mem_compl.mp (mem_product.mp hz').1) (mem_product.mp hz).1
  have hcard : T.card = 2 * H.card * Hᶜ.card := by
    rw [show T = _ from rfl, card_union_of_disjoint hdis, card_product, card_product]; ring
  have hne (z : F × F) (hz : z ∈ T) : z.1 ≠ z.2 := by
    rcases mem_union.mp hz with h | h <;> obtain ⟨h₁,h₂⟩ := mem_product.mp h
    · exact fun he ↦ mem_compl.mp h₂ (he ▸ h₁)
    · exact fun he ↦ mem_compl.mp h₁ (he.symm ▸ h₂)
  let key (z : T) : Key F :=
    let a := (z.val.1-z.val.2)/(x-y)
    (Units.mk0 a (div_ne_zero (sub_ne_zero.mpr (hne z z.property)) (sub_ne_zero.mpr hxy)),
      z.val.1 - a*x)
  have maps (z : T) : (↑(key z).1 : F)*x + (key z).2 = z.val.1 ∧
      (↑(key z).1 : F)*y + (key z).2 = z.val.2 := by
    dsimp [key]; constructor <;> field_simp [sub_ne_zero.mpr hxy] <;> ring
  rw [← hcard]
  apply card_le_card_of_injOn (s := (univ : Finset T)) key _ _ |>.trans' (by simp)
  · intro z _
    obtain ⟨h₁,h₂⟩ := maps z
    rcases mem_union.mp z.property with hz | hz <;> obtain ⟨ha,hb⟩ := mem_product.mp hz
    · apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact ⟨⟨x, mem_filter.mpr ⟨hx,h₁ ▸ ha⟩⟩, ⟨y, mem_sdiff.mpr ⟨hy,
        fun he ↦ (mem_compl.mp hb) (h₂ ▸ (mem_filter.mp he).2)⟩⟩⟩
    · apply mem_filter.mpr ⟨mem_univ _, ?_⟩
      exact ⟨⟨y, mem_filter.mpr ⟨hy,h₂ ▸ hb⟩⟩, ⟨x, mem_sdiff.mpr ⟨hx,
        fun he ↦ (mem_compl.mp ha) (h₁ ▸ (mem_filter.mp he).2)⟩⟩⟩
  · intro z _ w _ he
    apply Subtype.ext; apply Prod.ext
    · rw [← (maps z).1, ← (maps w).1, he]
    · rw [← (maps z).2, ← (maps w).2, he]

/-- **A proper affine partition has probability at least one half.**
Over a finite field of size $q$, let the mask $H$ contain $\lfloor q/2\rfloor$ elements and let
$S$ contain at least two distinct roots. At least half of the uniform pairs $(a,b)∈F^××F$ split
$S$ nontrivially according to membership of $ax+b$ in $H$.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Proposition D.7.7(3), p. 539, uses the nonzero squares for odd $q$ and two distinct
roots. The version for any set of at least two roots and any mask of size $\lfloor q/2\rfloor$,
also allowing even $q$, is proved here. -/
public theorem proper_at_least_half [Fintype F] (H S : Finset F) (hH : H.card = Fintype.card F / 2)
    (hs : 1 < S.card) : Fintype.card (Fˣ × F) ≤ 2 * (univ.filter fun k : Fˣ × F ↦
      (S.filter fun x ↦ (k.1 : F)*x + k.2 ∈ H).Nonempty ∧
      (S \ S.filter fun x ↦ (k.1 : F)*x + k.2 ∈ H).Nonempty).card := by
  apply le_trans _ (Nat.mul_le_mul_left 2 (sep_count H S hs))
  rw [Fintype.card_prod, Fintype.card_units, card_compl, hH]
  let q := Fintype.card F
  change (q-1)*q ≤ 2*(2*(q/2)*(q-q/2))
  have hq : 0 < q := Fintype.card_pos
  have hz : q-1+1=q := by omega
  have hc : q-q/2+q/2=q := by omega
  rcases (show q = 2*(q/2) ∨ q = 2*(q/2)+1 by omega) with h | h <;> nlinarith

private def leaf (S : Finset F) : List (Finset F) × ℕ := (if S = ∅ then [] else [S], 0)

/-- **Bounded-fuel affine root splitter.** For a finite root set $S$, mask $H$ and a depth-$d$
seed of independent affine keys, return the leaf sets and the number of trials used. Empty
and singleton sets stop immediately. A nonsingleton at depth zero is returned unresolved;
otherwise split by the root key and process both children with their own seeds. If a key is
constant on the block in its mask decision, only the unchanged child can require further work.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithms D.7.1–D.7.2, p. 540. This models the recursive distinct-root partition in
D.7.2, not the outer gcd peeling of D.7.1. -/
@[expose] public def run (H : Finset F) :
    (d : ℕ) → Finset F → Seed (Fˣ × F) d → List (Finset F) × ℕ
  | 0, S, _ => (if S = ∅ then [] else [S], 0)
  | d + 1, S, u => if S.card ≤ 1 then (if S = ∅ then [] else [S], 0) else
    let B := S.filter fun x ↦ (u.1.1 : F)*x + u.1.2 ∈ H
    let l := run H d B u.2.1
    let r := run H d (S \ B) u.2.2
    (l.1 ++ r.1, 1 + l.2 + r.2)

private lemma rz (H S : Finset F) (u : Seed (Key F) 0) : run H 0 S u = leaf S := rfl
private lemma rs (H S : Finset F) (d : ℕ) (u : Seed (Key F) (d + 1)) :
    run H (d + 1) S u = if S.card ≤ 1 then leaf S else
      let l := run H d (left H S u.1) u.2.1
      let r := run H d (right H S u.1) u.2.2
      (l.1 ++ r.1, 1 + l.2 + r.2) := rfl

omit [Field F] in
private lemma leaf_spec (S : Finset F) :
    (∀ U ∈ (leaf S).1, U.Nonempty) ∧ ∀ x : F,
      (leaf S).1.countP (fun U ↦ decide (x ∈ U)) = if x ∈ S then 1 else 0 := by
  by_cases h : S = ∅
  · simp [leaf, h]
  · simpa [leaf, h] using Finset.nonempty_iff_ne_empty.mpr h

/-- **Every run partitions its input.**
Over a field $F$, at every fuel and for every seed, the splitter on $S$ with mask $H$ returns
only nonempty leaves. Each root in $S$ is contained in exactly one leaf, and no element outside
$S$ occurs. In particular if no leaf has size above one, the output is precisely the singleton
partition, even for nonrandom seeds.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithm D.7.2, p. 540, recurses on complementary factors. Here the invariant is for
finite root sets and also covers partially resolved runs. -/
public theorem partition (H : Finset F) (d : ℕ) (S : Finset F) (u : Seed (Fˣ × F) d) :
    let W := (run H d S u).1
    (∀ U ∈ W, U.Nonempty) ∧ ∀ x : F, W.countP (fun U ↦ decide (x ∈ U)) =
      if x ∈ S then 1 else 0 := by
  induction d generalizing S with
  | zero => exact leaf_spec S
  | succ d ih =>
    rw [rs]; split
    · exact leaf_spec S
    · let L := left H S u.1
      let R := right H S u.1
      obtain ⟨hl,cl⟩ := ih L u.2.1
      obtain ⟨hr,cr⟩ := ih R u.2.2
      refine ⟨fun U hU ↦ (List.mem_append.mp hU).elim (hl U) (hr U), fun x ↦ ?_⟩
      rw [List.countP_append, cl, cr]
      by_cases hm : x ∈ S <;> by_cases hk : (u.1.1 : F)*x + u.1.2 ∈ H <;>
        simp [L, R, left, right, hm, hk]

private lemma exhausted (H : Finset F) (d : ℕ) (S : Finset F) (u : Seed (Fˣ × F) d)
    (h : ∃ U ∈ (run H d S u).1, 1 < U.card) : d ≤ (run H d S u).2 := by
  induction d generalizing S with
  | zero => omega
  | succ d ih =>
    rw [rs] at h ⊢
    split <;> rename_i hp
    · by_cases hz : S = ∅ <;> simp [hp, leaf, hz, hp.not_gt] at h
    · rw [ite_eq_right hp] at h
      obtain ⟨U, hU, hcard⟩ := h
      rcases List.mem_append.mp hU with hl | hr
      · have := ih _ u.2.1 ⟨U, hl, hcard⟩; dsimp only; omega
      · have := ih _ u.2.2 ⟨U, hr, hcard⟩; dsimp only; omega

private noncomputable def avg {I : Type*} [Fintype I] (f : I → ℝ) := (∑ i, f i) / Fintype.card I

private lemma avgnest {I J : Type*} [Fintype I] [Fintype J] (f : I × J → ℝ) :
    avg f = avg (fun i ↦ avg (fun j ↦ f (i,j))) := by
  simp only [avg, Fintype.sum_prod_type, Fintype.card_prod, Nat.cast_mul, ← sum_div]; ring

private lemma avgadd {I : Type*} [Fintype I] (f g : I → ℝ) :
    avg (fun i ↦ f i + g i) = avg f + avg g := by simp only [avg, sum_add_distrib, add_div]

private lemma avgconst {I : Type*} [Fintype I] [Nonempty I] (c : ℝ) : avg (fun _ : I ↦ c) = c := by
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]; field_simp

private lemma avgmono {I : Type*} [Fintype I] {f g : I → ℝ} (h : ∀ i, f i ≤ g i) :
    avg f ≤ avg g := div_le_div_of_nonneg_right (sum_le_sum fun i _ ↦ h i) (by positivity)

private lemma potential (H S : Finset F) (hn : 1 < S.card) (k : Key F) :
    (left H S k).card - 1 + ((right H S k).card - 1) +
      (if good H S k then 1 else 0) = S.card - 1 := by
  have h := card_sdiff_add_card_eq_card
    (filter_subset (fun x ↦ (k.1 : F)*x + k.2 ∈ H) S)
  change (right H S k).card + (left H S k).card = S.card at h
  simp only [good, ← card_pos]; split <;> omega

/-- **Expected affine trial count under bounded recursion.** In a finite field of order $q$,
fix a mask of size $\lfloor q/2\rfloor$ and a set $S$ of $r$ distinct roots. At every depth
budget $d$, the uniform mean over the entire seed tree of the number of affine trials is at
most $2\max(0,r-1)$. Only attempted partitions count, not preallocated keys, field operations
or the cost of computing polynomial gcds.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithm D.7.2, p. 540 and Lemma D.7.8, p. 541. The book gives expected polynomial
time for root finding; here the explicit constant bounds only affine trials in the distinct-root
stage. -/
public theorem expected_trials [Fintype F] (H : Finset F) (hH : H.card = Fintype.card F / 2)
    (d : ℕ) (S : Finset F) :
    (∑ u : Seed (Fˣ × F) d, ((run H d S u).2 : ℝ)) / Fintype.card (Seed (Fˣ × F) d) ≤
      2 * ((S.card - 1 : ℕ) : ℝ) := by
  change avg _ ≤ _
  induction d generalizing S with
  | zero => simp [avg, rz, leaf]
  | succ d ih =>
    by_cases hs : S.card ≤ 1
    · simp [avg, rs, hs, leaf]
    let L := left H S
    let R := right H S
    let cost (B : Finset F) (s : Seed (Fˣ × F) d) : ℝ := (run H d B s).2
    let W (k : Key F) := 1 + avg (cost (L k)) + avg (cost (R k))
    have heq : avg (fun u : Seed (Fˣ × F) (d + 1) ↦ ((run H (d + 1) S u).2 : ℝ)) = avg W := by
      simp only [rs, ite_eq_right hs, Nat.cast_add, Nat.cast_one]
      change avg (fun u : Key F × (Seed (Key F) d × Seed (Key F) d) ↦
        1 + cost (L u.1) u.2.1 + cost (R u.1) u.2.2) = _
      rw [avgnest]; congr 1; funext k
      rw [avgnest]
      change avg (fun a ↦ avg (fun b ↦ 1 + cost (L k) a + cost (R k) b)) = _
      simp only [avgadd, avgconst, W]
    rw [heq]
    let P : ℝ := ((S.card - 1 : ℕ) : ℝ)
    have hW (k) : W k ≤ 1 + 2 * P - 2 * (if good H S k then 1 else 0) := by
      have h := potential H S (lt_of_not_ge hs) k
      have hl := ih (L k); have hr := ih (R k)
      change avg (cost (L k)) ≤ _ at hl
      change avg (cost (R k)) ≤ _ at hr
      change 1 + avg (cost (L k)) + avg (cost (R k)) ≤ _
      have h' : (((L k).card - 1 : ℕ) : ℝ) + (((R k).card - 1 : ℕ) : ℝ) +
          (if good H S k then 1 else 0) = P := by
        by_cases hg : good H S k
        · rw [ite_eq_left hg] at h ⊢; dsimp only [P, L, R]; exact_mod_cast h
        · rw [ite_eq_right hg] at h ⊢; dsimp only [P, L, R]; exact_mod_cast h
      linarith
    have hprob := proper_at_least_half H S hH (lt_of_not_ge hs)
    apply (avgmono hW).trans
    dsimp only [avg]
    simp only [sum_sub_distrib, sum_const, card_univ, nsmul_eq_mul, ← mul_sum, sum_boole]
    apply (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Key F))).mpr
    change Fintype.card (Key F) ≤ 2 * (univ.filter (good H S)).card at hprob
    have hr : (Fintype.card (Key F) : ℝ) ≤ 2 * (univ.filter (good H S)).card := by
      exact_mod_cast hprob
    dsimp only [P]; linarith

/-- **Recover from singleton leaves or signal insufficient depth.** For a root set $S$, mask
$H$, depth $d$ and seed $u$, inspect the leaves of the recursive run. Return their union if
every leaf is a singleton, or none if any leaf remains unresolved.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithm D.7.2, p. 540, combines recursive root outputs; the bounded-depth failure
outcome is added here. -/
@[expose] public def recover (H : Finset F) (d : ℕ) (S : Finset F) (u : Seed (Fˣ × F) d) :
    Option (Finset F) :=
  let W := (run H d S u).1
  if W.all (fun U ↦ decide (U.card = 1)) then some (W.toFinset.biUnion id) else none

/-- **Recovery and finite-fuel failure bound.** Let $S$ contain $r$ distinct roots over a
finite field of order $q$, let $|H|=\lfloor q/2\rfloor$, and draw the seed uniformly at
positive depth $d$. Every run returns either exactly $S$ or none; the fraction returning
none is at most $2\max(0,r-1)/d$. The bound tends to zero without ruling out individual
unlucky seeds at any fixed depth.

Source: V. Guruswami, A. Rudra and M. Sudan, [*Essential Coding Theory*](https://cse.buffalo.edu/faculty/atri/courses/coding-theory/book/web-coding-book.pdf), version of August 26, 2025,
Appendix D, Algorithms D.7.1–D.7.2, p. 540 and Lemma D.7.8, p. 541 (root-finding correctness and
expected runtime). This bound concerns depth-limited trials on distinct roots, not multiplicity
extraction or the book's arithmetic runtime. -/
public theorem recovery [Fintype F] (H : Finset F) (hH : H.card = Fintype.card F / 2)
    {d : ℕ} (hd : 0 < d) (S : Finset F) :
    (∀ u, recover H d S u = some S ∨ recover H d S u = none) ∧
      ((univ.filter fun u ↦ recover H d S u = none).card : ℝ) / Fintype.card (Seed (Fˣ × F) d) ≤
        2 * ((S.card - 1 : ℕ) : ℝ) / d := by
  constructor
  · intro u
    by_cases hW : ((run H d S u).1.all fun U ↦ decide (U.card = 1)) = true
    · left
      simp only [recover, hW, if_pos]
      congr 1
      ext x
      have h := (partition H d S u).2 x
      rw [mem_biUnion]; simp only [List.mem_toFinset, id_eq]
      rw [← show (0 < ((run H d S u).1.countP fun U ↦ decide (x ∈ U))) ↔ x ∈ S by
        rw [h]; split <;> simp_all]
      simp only [List.countP_pos_iff, decide_eq_true_eq]
    · exact Or.inr (by simp [recover, hW])
  · let B := univ.filter fun u ↦ recover H d S u = none
    have hB : B.card * d ≤ ∑ u, (run H d S u).2 := by
      rw [← Nat.nsmul_eq_mul, ← sum_const]
      apply (sum_le_sum (g := fun u ↦ (run H d S u).2) ?_).trans
        (sum_le_sum_of_subset_of_nonneg (subset_univ B) (by simp))
      intro u hu
      have hn := (mem_filter.mp hu).2
      change recover H d S u = none at hn
      apply exhausted
      by_contra! he
      have hall : (run H d S u).1.all (fun U ↦ decide (U.card = 1)) = true := by
        apply List.all_eq_true.mpr; intro U hU
        exact decide_eq_true (le_antisymm (he U hU) (card_pos.mpr ((partition H d S u).1 U hU)))
      simp [recover, hall] at hn
    have he := expected_trials H hH d S
    have h := (div_le_iff₀ (by exact_mod_cast Fintype.card_pos (α := Seed (Fˣ × F) d))).mp he
    apply (div_le_div_iff₀ (by exact_mod_cast Fintype.card_pos (α := Seed (Fˣ × F) d))
      (by exact_mod_cast hd)).mpr
    exact le_trans (by exact_mod_cast hB) h

end MathlibExt.Coding.RecursiveRootSplitting
