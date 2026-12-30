/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.GroupedMoment
public import MathlibExt.Combinatorics.FourFiveColouring.ResidualProfile
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Concentrate losses from higher residual conflicts, including losses with no fired single
blocker. The distinguished label does not need to activate. -/

@[expose] public section

namespace FourFiveColouring

namespace HigherCharge

open Finset DuplicateDiagrams MarkedTriangleIncidence AlternatingSquare FiniteNibble

/-- **Companions of a fixed label.** For a family $F$ and label $b$ take all $S\setminus\{b\}$
with $S\in F$ and $b\in S$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
def others {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (b : E) :=
  (F.filter (b ∈ ·)).image (·.erase b)

private theorem empty_of_mem {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (T : Finset E)
    {b : E} (hb : b ∈ T) : link (others F b) T = ∅ := by
  apply eq_empty_iff_forall_notMem.mpr
  intro S hS
  obtain ⟨h,su⟩ := mem_filter.mp hS
  obtain ⟨U,_,rfl⟩ := mem_image.mp h
  exact (notMem_erase b U) (su hb)

private theorem pinned {E : Type*} [DecidableEq E] (F : Finset (Finset E)) (b : E) (T : Finset E) :
    (link (others F b) T).card ≤ (link F (insert b T)).card := by
  apply (card_le_card (t := (link F (insert b T)).image (·.erase b)) ?_).trans card_image_le
  intro S hS
  obtain ⟨h,su⟩ := mem_filter.mp hS
  obtain ⟨U,hU,rfl⟩ := mem_image.mp h
  obtain ⟨hf,hb⟩ := mem_filter.mp hU
  exact mem_image.mpr ⟨U,mem_filter.mpr ⟨hf,insert_subset hb (su.trans (erase_subset ..))⟩,rfl⟩

private theorem full_pin {E : Type*} [DecidableEq E] (F : Finset (Finset E)) {k : ℕ}
    (uni : ∀ U ∈ F, U.card = k) (I : Finset E) (v : E → ℝ) {B : ℝ} (hv : ∀ b ∈ I, v b ≤ B)
    (hB : 0 ≤ B) (T : Finset E) (ht : T.card = k - 1) :
    GroupedMoment.linkMass I (others F) v T ≤ B * (k * ((link F T).card : ℝ)) := by
  classical
  let J := link F T
  let P := J.biUnion id
  have hp : P.card ≤ J.card * k := card_biUnion_le_card_mul J id k
    (fun U hU => (uni U (mem_filter.mp hU).1).le)
  have hit {b : E} (h : (link (others F b) T).Nonempty) : link (others F b) T = {T} ∧ b ∈ P := by
    have eq {S : Finset E} (hs : S ∈ link (others F b) T) : S = T := by
      obtain ⟨hf,hss⟩ := mem_filter.mp hs
      obtain ⟨U,hu,rfl⟩ := mem_image.mp hf
      refine (eq_of_subset_of_card_le hss ?_).symm
      rw [card_erase_of_mem (mem_filter.mp hu).2,uni U (mem_filter.mp hu).1,ht]
    obtain ⟨S,hS⟩ := h
    have he := eq hS
    subst S
    obtain ⟨U,hU,hT⟩ := mem_image.mp (mem_filter.mp hS).1
    have hJ : U ∈ J := mem_filter.mpr ⟨(mem_filter.mp hU).1,hT ▸ erase_subset b U⟩
    refine ⟨Subset.antisymm (fun S hh => mem_singleton.mpr (eq hh))
      (singleton_subset_iff.mpr hS),?_⟩
    exact mem_biUnion.mpr ⟨U,hJ,(mem_filter.mp hU).2⟩
  calc
    _ ≤ ∑ b ∈ I, if b ∈ P then B else 0 := by
      apply sum_le_sum
      intro b hb
      by_cases h : (link (others F b) T).Nonempty
      · have hh := hit h
        change v b * ((link (others F b) T).card : ℝ) ≤ _
        simp only [hh.1,card_singleton,Nat.cast_one,mul_one,ite_eq_left hh.2]
        exact hv b hb
      · change v b * ((link (others F b) T).card : ℝ) ≤ _
        rw [not_nonempty_iff_eq_empty.mp h,card_empty,Nat.cast_zero,mul_zero]
        split <;> first | exact hB | exact le_rfl
    _ ≤ B * P.card := by
      rw [← sum_filter,sum_const,nsmul_eq_mul,mul_comm]
      apply mul_le_mul_of_nonneg_left _ hB
      exact_mod_cast card_le_card (show I.filter (· ∈ P) ⊆ P from fun _ h => (mem_filter.mp h).2)
    _ ≤ _ := mul_le_mul_of_nonneg_left (by exact_mod_cast hp.trans_eq (Nat.mul_comm ..)) hB

/-- **Normalized link bounds for higher companions.** For an old matching, $n>0$ vertices, at most
$n$ colours, $k=3,4$ and $0\leq q$ with $qd\leq1$ at residual scale $d$, assign nonnegative owner
weights of total at most $U$ and maximum at most $P\geq0$. In the grouped family of companions the
normalized empty link is at most $U(qd)^{k-1}$ and nonempty links of size at most $k-1$ are
bounded by $(U+Pkd)/n$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem budgets {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (I : Finset (Label V C)) (v : Label V C → ℝ) (hv : ∀ b ∈ I, 0 ≤ v b) {U P : ℝ}
    (hu : (∑ b ∈ I, v b) ≤ U) (hP : ∀ b ∈ I, v b ≤ P) (hp : 0 ≤ P)
    (k : ℕ) (h3 : 3 ≤ k) (h4 : k ≤ 4) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : q * ResidualProfile.D (Fintype.card V) ≤ 1) :
    let n := Fintype.card V
    let d := ResidualProfile.D n
    let F := ResidualProfile.family (chart V C).support (system B) M H k
    GroupedMoment.linkMass I (others F) v ∅ * q ^ (k - 1) ≤ U * (q * d) ^ (k - 1) ∧
      ∀ T : Finset (Label V C), T.Nonempty → T.card ≤ k - 1 →
        GroupedMoment.linkMass I (others F) v T * q ^ (k - 1 - T.card) ≤ (U + P * k * d) / n := by
  classical
  intro n d F
  have hU := (sum_nonneg hv).trans hu
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have unif (S : Finset (Label V C)) (hS : S ∈ F) := ResidualProfile.uniform _ _ _ _ _ hS
  constructor
  · have bnd (b : Label V C) : (others F b).card ≤ d ^ (k - 1) := by
      have h := ResidualProfile.cap B M H hm hk hn k (by omega) h4 {b}
        (singleton_nonempty b) (by simp; omega)
      apply card_image_le.trans
      simpa only [link,singleton_subset_iff,card_singleton] using h
    calc
      _ ≤ ((∑ b ∈ I, v b) * d ^ (k - 1)) * q ^ (k - 1) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        unfold GroupedMoment.linkMass
        simp only [empty_subset,filter_true,sum_mul]
        exact sum_le_sum fun b hb => mul_le_mul_of_nonneg_left (by exact_mod_cast bnd b) (hv b hb)
      _ = (∑ b ∈ I, v b) * (q * d) ^ (k - 1) := by rw [mul_pow]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hu (by positivity)
  · intro T hT ht
    apply (le_div_iff₀ hnr).mpr
    by_cases hfull : T.card = k - 1
    · rw [hfull,Nat.sub_self,pow_zero,mul_one]
      have hs := ResidualProfile.saving B M H hm hk hn k h3 h4 T (by omega) (by omega)
      have exp : k - T.card = 1 := by omega
      rw [exp,pow_one] at hs
      have hc : ((link F T).card : ℝ) * n ≤ d := by exact_mod_cast hs
      have hh := mul_le_mul_of_nonneg_right (full_pin F unif I v hP hp T hfull) hnr.le
      nlinarith only [hh,mul_le_mul_of_nonneg_left hc (show 0 ≤ P * (k : ℝ) by positivity),hU]
    · let j := k - 1 - T.card
      have col (b : Label V C) : ((link (others F b) T).card : ℝ) * q ^ j * n ≤ 1 := by
        by_cases hb : b ∈ T
        · simp [empty_of_mem F T hb]
        have eq := card_insert_of_notMem hb
        have hi := ResidualProfile.saving B M H hm hk hn k h3 h4 (insert b T)
          (by have hcard := card_pos.mpr hT; omega) (by omega)
        have exp : k - (insert b T).card = j := by dsimp [j]; omega
        rw [exp] at hi
        have hi' : ((link (others F b) T).card : ℝ) * n ≤ (d : ℝ) ^ j := by
          exact_mod_cast (Nat.mul_le_mul_right n (pinned F b T)).trans hi
        calc
          _ = (((link (others F b) T).card : ℝ) * n) * q ^ j := by ring
          _ ≤ d ^ j * q ^ j := mul_le_mul_of_nonneg_right hi' (by positivity)
          _ = (q * d) ^ j := by rw [mul_pow]; ring
          _ ≤ 1 := pow_le_one₀ (by positivity) hsmall
      change (∑ b ∈ I, v b * ((link (others F b) T).card : ℝ)) * q ^ j * n ≤ _
      simp only [sum_mul]
      refine (sum_le_sum (fun b hb => ?_)).trans (hu.trans (le_add_of_nonneg_right (by positivity)))
      calc
        _ = v b * (((link (others F b) T).card : ℝ) * q ^ j * n) := by ring
        _ ≤ v b * 1 := mul_le_mul_of_nonneg_left (col b) (hv b hb)
        _ = _ := mul_one _

/-- **Activated companions of higher conflicts.** Under the higher companion link hypotheses (a
matching, $n>0$, at most $n$ colours, $k=3,4$, nonnegative owner weights of total at most $U$ and
maximum $P\geq0$, $0\leq q$ and $qd\leq1$), a nonnegative finite law with inclusion masses
$q^{|T|}$ has mass at most $4^{-r}$ above or at the degree-$(k-1)$ cutoff with budgets
$U(qd)^{k-1}$ and $(U+Pkd)/n$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem tail {V C Ω : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C] [Fintype Ω]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V)
    (I : Finset (Label V C)) (v : Label V C → ℝ) (hv : ∀ b ∈ I, 0 ≤ v b) {U P : ℝ}
    (hu : (∑ b ∈ I, v b) ≤ U) (hP : ∀ b ∈ I, v b ≤ P) (hp : 0 ≤ P)
    (k : ℕ) (h3 : 3 ≤ k) (h4 : k ≤ 4) (X : Ω → Finset (Label V C)) (w : Ω → ℝ)
    (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q) (hsmall : q * ResidualProfile.D (Fintype.card V) ≤ 1)
    (law : ∀ T : Finset (Label V C), (∑ ω, if T ⊆ X ω then w ω else 0) = q ^ T.card) (r : ℕ) :
    let n := Fintype.card V
    let d := ResidualProfile.D n
    let F := ResidualProfile.family (chart V C).support (system B) M H k
    (∑ ω, if GroupedMoment.cutoff (k - 1) r (U * (q * d) ^ (k - 1)) ((U + P * k * d) / n) ≤
      GroupedMoment.count I (others F) v (X ω) then w ω else 0) ≤ (1 / 4 : ℝ) ^ r := by
  classical
  intro n d F
  have hU := (sum_nonneg hv).trans hu
  have hnr : 0 < (n : ℝ) := by exact_mod_cast hn
  have unif (S : Finset (Label V C)) (hS : S ∈ F) := ResidualProfile.uniform _ _ _ _ _ hS
  have cardF (b : Label V C) (_ : b ∈ I) (S : Finset (Label V C)) (h : S ∈ others F b) :
      S.card = k - 1 := by
    obtain ⟨U',hU',rfl⟩ := mem_image.mp h
    rw [card_erase_of_mem (mem_filter.mp hU').2,unif _ (mem_filter.mp hU').1]
  apply GroupedMoment.tail I (others F) v hv cardF X w hw hq (by positivity) (by positivity) law
  · exact (budgets B M H hm hk hn I v hv hu hP hp k h3 h4 hq hsmall).1
  · exact (budgets B M H hm hk hn I v hv hu hP hp k h3 h4 hq hsmall).2

/-- **Normalized companion links at one owner.** For an old matching, $n>0$, at most $n$ colours,
$k=3,4$ and $0\leq q$ with $qd\leq1$, the number of size-$(k-1)$ companion sets through a pin $T$
at a fixed owner, times $q^{k-1-|T|}$, is at most one for $|T|\leq k-1$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem owner_normal {V C : Type*} [Fintype V] [Fintype C] [DecidableEq V] [DecidableEq C]
    (B M H : Finset (Label V C)) (hm : Matching (chart V C).support M)
    (hk : Fintype.card C ≤ Fintype.card V) (hn : 0 < Fintype.card V) (k : ℕ)
    (h3 : 3 ≤ k) (h4 : k ≤ 4) {q : ℝ} (hq : 0 ≤ q)
    (hsmall : q * ResidualProfile.D (Fintype.card V) ≤ 1)
    (b : Label V C) (T : Finset (Label V C)) (ht : T.card ≤ k - 1) :
    let F := ResidualProfile.family (chart V C).support (system B) M H k
    ((link (others F b) T).card : ℝ) * q ^ (k - 1 - T.card) ≤ 1 := by
  classical
  intro F
  let d := ResidualProfile.D (Fintype.card V)
  let j := k - 1 - T.card
  by_cases hb : b ∈ T
  · simp [empty_of_mem F T hb]
  have eq := card_insert_of_notMem hb
  have hd := ResidualProfile.cap B M H hm hk hn k (by omega) h4 (insert b T) (insert_nonempty ..)
    (by omega)
  have he : k - (insert b T).card = j := by dsimp [j]; omega
  rw [he] at hd
  calc
    _ ≤ (d : ℝ) ^ j * q ^ j := mul_le_mul_of_nonneg_right
      (by exact_mod_cast (pinned F b T).trans hd) (by positivity)
    _ = (q * d) ^ j := by rw [mul_pow]; ring
    _ ≤ _ := pow_le_one₀ (by positivity) hsmall

end HigherCharge

end FourFiveColouring
