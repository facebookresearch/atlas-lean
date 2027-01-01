/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.FiniteRingFiniteBasis.CriticalReduction
public import Mathlib.RingTheory.TwoSidedIdeal.Basic

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Set.Card

/-!
# Counting generators from a nilpotent ideal

In a critical ring, fewer than $c$ extra generators are needed from an ideal whose products of
$c$ factors vanish. On any irredundant choice of ideal generators, set a subset of them to zero.
The resulting equations separate monomials by the set of ideal generators they use.
-/

namespace MathlibExt.Algebra.FiniteRingFiniteBasis

open MathlibExt.Algebra.VarietyIdentitiesShared

private abbrev Poly (ι : Type) := MonoidAlgebra ℤ (FreeSemigroup ι)

private noncomputable abbrev ev {ι R : Type} [NonUnitalRing R] (x : ι → R) :=
  MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)

private noncomputable def gen {ι : Type} (i : ι) : Poly ι :=
  MonoidAlgebra.ofMagma ℤ _ (FreeSemigroup.of i)

private theorem on_gen {ι R : Type} [NonUnitalRing R] (x : ι → R) (i : ι) : ev x (gen i) = x i :=
  DFunLike.congr_fun ((MonoidAlgebra.liftMagma ℤ).symm_apply_apply (FreeSemigroup.lift x))
    (FreeSemigroup.of i)

private theorem after {ι κ R : Type} [NonUnitalRing R] (x : ι → R) (p : κ → Poly ι) (f : Poly κ) :
    ev x (ev p f) = ev (fun i => ev x (p i)) f := by
  have e : (ev x).comp (ev p) = ev (fun i => ev x (p i)) := by
    apply MonoidAlgebra.nonUnitalAlgHom_ext' ℤ
    apply FreeSemigroup.hom_ext
    funext i
    change ev x (ev p (gen i)) = ev _ (gen i)
    rw [on_gen, on_gen]
  exact DFunLike.congr_fun e f

private theorem via {ι R C : Type} [NonUnitalRing R] [NonUnitalRing C] (h : R →ₙ+* C)
    (x : ι → R) (f : Poly ι) : h (ev x f) = ev (h ∘ x) f := by
  have he : h.toMulHom.comp (FreeSemigroup.lift x) = FreeSemigroup.lift (h ∘ x) :=
    FreeSemigroup.hom_ext rfl
  change h (∑ m ∈ f.coeff.support, f.coeff m • FreeSemigroup.lift x m) =
    ∑ m ∈ f.coeff.support, f.coeff m • FreeSemigroup.lift (h ∘ x) m
  simp only [map_sum, map_zsmul]
  exact Finset.sum_congr rfl fun m _ => congrArg (f.coeff m • ·) (DFunLike.congr_fun he m)

private theorem all_fibers {R I V : Type} [AddCommGroup R] [DecidableEq V] (T : Finset V)
    (D : Finset I) (tag : I → Finset V) (v : I → R) (sub : ∀ i ∈ D, tag i ⊆ T)
    (small : ∀ U ⊂ T, (∑ i ∈ D with tag i ⊆ U, v i) = 0)
    (large : ∀ i ∈ D, tag i = T → v i = 0) : ∑ i ∈ D, v i = 0 := by
  classical
  let b (U : Finset V) := ∑ i ∈ D with tag i = U, v i
  have hb (U : Finset V) (hU : U ⊆ T) : b U = 0 := by
    induction U using Finset.strongInduction with
    | H U ih =>
      by_cases he : U = T
      · subst U
        exact Finset.sum_eq_zero fun i hi => large i (Finset.mem_filter.mp hi).1
          (Finset.mem_filter.mp hi).2
      have hs : ∑ W ∈ U.powerset, b W = 0 := by
        simpa only [b, Finset.sum_fiberwise_eq_sum_filter, Finset.mem_powerset] using
          small U (Finset.ssubset_iff_subset_ne.mpr ⟨hU, he⟩)
      rw [Finset.sum_eq_single U] at hs
      · exact hs
      · intro W hW hne
        have inc := Finset.mem_powerset.mp hW
        exact ih W (Finset.ssubset_iff_subset_ne.mpr ⟨inc, hne⟩) (inc.trans hU)
      · simp
  rw [← Finset.sum_fiberwise_of_maps_to (fun i hi => Finset.mem_powerset.mpr (sub i hi)) v]
  exact Finset.sum_eq_zero fun U hU => hb U (Finset.mem_powerset.mp hU)

private def tags {ι : Type} [DecidableEq ι] (T : Finset ι) (m : FreeSemigroup ι) :=
  (m.head :: m.tail).toFinset ∩ T

private theorem tags_cons {ι : Type} [DecidableEq ι] (T : Finset ι) (i : ι) (m : FreeSemigroup ι) :
    tags T (FreeSemigroup.of i * m) = if i ∈ T then insert i (tags T m) else tags T m := by
  ext j
  by_cases h : i ∈ T <;> simp [tags, h]

private theorem restricted {ι R : Type} [DecidableEq ι] [NonUnitalRing R]
    (T U : Finset ι) (x : ι → R) (m : FreeSemigroup ι) :
    FreeSemigroup.lift (fun i => if i ∈ T ∧ i ∉ U then 0 else x i) m =
      if tags T m ⊆ U then FreeSemigroup.lift x m else 0 := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i => by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> simp [tags, ht, hu]
  | ih2 i m _ ih =>
    simp only [tags_cons, map_mul, FreeSemigroup.lift_of, ih]
    by_cases ht : i ∈ T <;> by_cases hu : i ∈ U <;> by_cases hm : tags T m ⊆ U <;>
      simp [ht, hu, hm, Finset.insert_subset_iff]

private theorem compress {ι R : Type} [DecidableEq ι] [NonUnitalRing R] (J : TwoSidedIdeal R)
    (T : Finset ι) (x : ι → R) (hx : ∀ i ∈ T, x i ∈ J) (m : FreeSemigroup ι) :
    tags T m = ∅ ∨ ∃ (a : R) (l : List R), a ∈ J ∧ (∀ b ∈ l, b ∈ J) ∧
      (tags T m).card ≤ l.length + 1 ∧ FreeSemigroup.lift x m = l.foldl (· * ·) a := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i =>
    by_cases hi : i ∈ T
    · exact Or.inr ⟨x i, [], hx i hi, by simp, by simp [tags, hi], rfl⟩
    · exact Or.inl (by simp [tags, hi])
  | ih2 i m _ ih =>
    rw [tags_cons, map_mul, FreeSemigroup.lift_of]
    rcases ih with h | ⟨a, l, ha, hl, hlen, he⟩
    · by_cases hi : i ∈ T
      · right
        exact ⟨_, [], J.mul_mem_right _ _ (hx i hi), by simp, by simp [hi, h], rfl⟩
      · exact Or.inl (by simp [hi, h])
    · right
      have assoc (u b : R) (s : List R) : u * s.foldl (· * ·) b = s.foldl (· * ·) (u * b) := by
        induction s generalizing b with
        | nil => rfl
        | cons t s ih => simp only [List.foldl_cons, mul_assoc, ih]
      rw [he, assoc]
      by_cases hi : i ∈ T
      · refine ⟨x i, a :: l, hx i hi, ?_, ?_, rfl⟩
        · simpa using And.intro ha hl
        · simp only [ite_eq_left hi, List.length_cons]
          exact (Finset.card_insert_le _ _).trans (Nat.succ_le_succ hlen)
      · exact ⟨x i * a, l, J.mul_mem_left _ _ ha, hl, by simpa [hi] using hlen, rfl⟩

private theorem crit_on_subring {R : Type} [NonUnitalRing R] [Finite R] (f : RingWord)
    (proper : ∀ (H : NonUnitalSubring R) (S : Type) [NonUnitalRing S] [Finite S] (p : H →ₙ+* S),
      Function.Surjective p → Nat.card S < Nat.card R → IsRingIdentity S f)
    (H : NonUnitalSubring R) (hH : H ≠ ⊤) : IsRingIdentity H f := by
  apply proper H H (NonUnitalRingHom.id H) Function.surjective_id
  apply Set.ncard_lt_card (s := (H : Set R))
  exact fun h => hH (SetLike.coe_injective h)

private theorem rank_of_minimal (R : Type) [NonUnitalRing R] (crit : IsIdentityCritical R)
    (J : TwoSidedIdeal R) (c : ℕ) (hc : 0 < c)
    (nil : ∀ a ∈ J, ∀ l : List R, (∀ b ∈ l, b ∈ J) → c ≤ l.length + 1 → l.foldl (· * ·) a = 0)
    (E T : Finset R) (hJ : (T : Set R) ⊆ J)
    (hgen : NonUnitalSubring.closure ((E : Set R) ∪ T) = ⊤)
    (minimal : ∀ U ⊂ T, NonUnitalSubring.closure ((E : Set R) ∪ U) ≠ ⊤) : T.card < c := by
  classical
  by_contra! ht
  let x (i : R) := if i ∈ E ∪ T then i else 0
  have surj : Function.Surjective (ev x) := by
    let φ : Poly R →ₙ+* R := (ev x : Poly R →ₙ+* R)
    have h : NonUnitalSubring.closure ((E : Set R) ∪ T) ≤ φ.range := by
      apply NonUnitalSubring.closure_le.mpr
      intro i hi
      exact ⟨gen i, (on_gen x i).trans (ite_eq_left (Finset.mem_union.mpr hi))⟩
    rw [hgen] at h
    exact fun v => h (show v ∈ (⊤ : NonUnitalSubring R) from trivial)
  obtain ⟨_, f, bad, prop⟩ := crit
  apply bad
  intro a
  let p (i : ℕ) := Function.surjInv surj (a i)
  let g := ev p f
  have px : (fun i => ev x (p i)) = a := funext fun i => Function.rightInverse_surjInv surj (a i)
  rw [← px, ← after]
  change (∑ m ∈ g.coeff.support, g.coeff m • FreeSemigroup.lift x m) = 0
  apply all_fibers T _ (tags T) _ (fun m _ => Finset.inter_subset_right)
  · intro U hU
    let K := NonUnitalSubring.closure ((E : Set R) ∪ U)
    let y (i : R) := if i ∈ T ∧ i ∉ U then 0 else x i
    have hy (i : R) : y i ∈ K := by
      by_cases hi : i ∈ T ∧ i ∉ U
      · simpa only [y, ite_eq_left hi] using K.zero_mem
      by_cases inc : i ∈ E ∪ T
      · have mem : i ∈ E ∨ i ∈ U := by
          rcases Finset.mem_union.mp inc with he | ht'
          · exact Or.inl he
          · exact Or.inr (by by_contra h; exact hi ⟨ht', h⟩)
        simp only [y, ite_eq_right hi, x, ite_eq_left inc]
        exact NonUnitalSubring.subset_closure mem
      · simpa only [y, ite_eq_right hi, x, ite_eq_right inc] using K.zero_mem
    let z (i : R) : K := ⟨y i, hy i⟩
    have hz : ev z g = 0 := (after z p f).trans (crit_on_subring f prop K (minimal U hU) _)
    have he := (via (NonUnitalSubringClass.subtype K) z g).symm.trans
      ((congrArg Subtype.val hz).trans rfl)
    change (∑ m ∈ g.coeff.support, g.coeff m • FreeSemigroup.lift y m) = 0 at he
    simpa only [y, restricted, smul_ite, smul_zero, Finset.sum_filter] using he
  · intro m _ hm
    have hx (i : R) (hi : i ∈ T) : x i ∈ J := by
      simp only [x, ite_eq_left (Finset.mem_union_right E hi)]
      exact hJ hi
    rcases compress J T x hx m with h | ⟨v, l, hv, hl, bound, he⟩
    · rw [hm] at h
      simp [h] at ht
      omega
    · rw [hm] at bound
      rw [he, nil v hv l hl (ht.trans bound), smul_zero]

/-- **Generators from a nilpotent ideal in a critical ring.** Let $R$ be a finite critical
associative ring, not necessarily unital, and $J$ a two-sided ideal whose products of $c$ or more
elements vanish, where $c>0$. If a finite set $E$ together with $J$ generates $R$, then $E$
together with fewer than $c$ elements of $J$ generates $R$. Criticality means that some identity
fails on $R$ but holds in every strictly smaller homomorphic image of any subring of $R$.

Source: [S. Oates Macdonald and M. R. Vaughan-Lee, *Varieties that make one Cross*
(§1, criticality)][oates1978cross]; the bound follows by grouping monomials by their support. -/
public theorem exists_few_ideal_generators (R : Type) [NonUnitalRing R] [Finite R]
    (crit : IsIdentityCritical R) (J : TwoSidedIdeal R) (c : ℕ) (hc : 0 < c)
    (nil : ∀ a ∈ J, ∀ l : List R, (∀ b ∈ l, b ∈ J) → c ≤ l.length + 1 → l.foldl (· * ·) a = 0)
    (E : Finset R) (hgen : NonUnitalSubring.closure ((E : Set R) ∪ J) = ⊤) :
    ∃ T : Finset R, T.card < c ∧ (T : Set R) ⊆ J ∧
      NonUnitalSubring.closure ((E : Set R) ∪ T) = ⊤ := by
  classical
  let P (n : ℕ) := ∃ T : Finset R, T.card = n ∧ (T : Set R) ⊆ J ∧
    NonUnitalSubring.closure ((E : Set R) ∪ T) = ⊤
  have ex : ∃ n, P n := by
    let T := (Set.toFinite (J : Set R)).toFinset
    have he : (T : Set R) = J := Set.Finite.coe_toFinset _
    exact ⟨_, T, rfl, he.subset, he.symm ▸ hgen⟩
  obtain ⟨T, hn, hJ, hT⟩ := Nat.find_spec ex
  refine ⟨T, rank_of_minimal R crit J c hc nil E T hJ hT ?_, hJ, hT⟩
  intro U hU hu
  apply Nat.find_min ex ((Finset.card_lt_card hU).trans_eq hn)
  exact ⟨U, rfl, (Finset.coe_subset.mpr hU.subset).trans hJ, hu⟩

private def colors {ι β : Type} [DecidableEq β] (label : ι → Finset β) (m : FreeSemigroup ι) :=
  (m.head :: m.tail).foldr (fun i U => label i ∪ U) ∅

private theorem colored_mask {ι β R : Type} [DecidableEq β] [NonUnitalRing R]
    (label : ι → Finset β) (U : Finset β) (x : ι → R) (m : FreeSemigroup ι) :
    FreeSemigroup.lift (fun i => if label i ⊆ U then x i else 0) m =
      if colors label m ⊆ U then FreeSemigroup.lift x m else 0 := by
  induction m using FreeSemigroup.recOnMul with
  | ih1 i => simp [colors]
  | ih2 i m _ ih =>
    change _ = if label i ∪ colors label m ⊆ U then _ else 0
    simp only [map_mul, FreeSemigroup.lift_of, ih, Finset.union_subset_iff]
    split <;> split <;> simp_all

/-- **A critical ring detects a word using every required label.** Suppose the elements $x_i$
generate a finite critical associative ring $R$ as a non-unital ring. Assign each generator a
subset of a finite set of labels. Suppose that for each proper subset $U$ of labels, all the
generators labelled entirely in $U$ lie in some proper subring. Then some nonzero product of
generators uses, between its factors, every label. The product has positive length.

Source: [S. Oates Macdonald and M. R. Vaughan-Lee, *Varieties that make one Cross*
(§1, p. 368)][oates1978cross]; the word assertion follows from the separating identity. -/
public theorem exists_covering_word_of_critical (R ι β : Type) [NonUnitalRing R] [Fintype β]
    [DecidableEq β] (crit : IsIdentityCritical R) (x : ι → R)
    (hgen : Function.Surjective (MonoidAlgebra.liftMagma ℤ (FreeSemigroup.lift x)))
    (label : ι → Finset β) (small : ∀ U ⊂ (Finset.univ : Finset β),
      ∃ H : NonUnitalSubring R, H ≠ ⊤ ∧ ∀ i, label i ⊆ U → x i ∈ H) :
    ∃ m : FreeSemigroup ι, FreeSemigroup.lift x m ≠ 0 ∧
      (m.head :: m.tail).foldr (fun i U => label i ∪ U) ∅ = Finset.univ := by
  classical
  by_contra! fail
  obtain ⟨_, f, bad, prop⟩ := crit
  apply bad
  intro a
  let p (i : ℕ) := Function.surjInv hgen (a i)
  let g := ev p f
  have px : (fun i => ev x (p i)) = a := funext fun i => Function.rightInverse_surjInv hgen (a i)
  rw [← px, ← after]
  change (∑ m ∈ g.coeff.support, g.coeff m • FreeSemigroup.lift x m) = 0
  apply all_fibers Finset.univ _ (colors label) _ (fun _ _ => Finset.subset_univ _)
  · intro U hU
    obtain ⟨H, hH, keep⟩ := small U hU
    let y (i : ι) := if label i ⊆ U then x i else 0
    have hy (i : ι) : y i ∈ H := by
      by_cases h : label i ⊆ U
      · simpa only [y, ite_eq_left h] using keep i h
      · simpa only [y, ite_eq_right h] using H.zero_mem
    let z (i : ι) : H := ⟨y i, hy i⟩
    have hz : ev z g = 0 := (after z p f).trans (crit_on_subring f prop H hH _)
    have he := (via (NonUnitalSubringClass.subtype H) z g).symm.trans
      ((congrArg Subtype.val hz).trans rfl)
    change (∑ m ∈ g.coeff.support, g.coeff m • FreeSemigroup.lift y m) = 0 at he
    simpa only [y, colored_mask, smul_ite, smul_zero, Finset.sum_filter] using he
  · intro m _ hm
    by_cases hv : FreeSemigroup.lift x m = 0
    · rw [hv, smul_zero]
    · exact ((fail m hv) hm).elim

end MathlibExt.Algebra.FiniteRingFiniteBasis
