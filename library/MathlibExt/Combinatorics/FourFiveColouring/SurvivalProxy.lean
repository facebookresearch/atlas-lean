/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.FourFiveColouring.FiniteNibble
public import MathlibExt.Combinatorics.FourFiveColouring.HistoryUnion
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Compare true survival to the event of no raw single-blocker activation. All estimates
are before conditioning on survival. The mismatch is quadratic under the local degree bounds. -/

@[expose] public section

namespace FourFiveColouring

namespace SurvivalProxy

open Finset FiniteNibble HistoryUnion

/-- **Witnesses at a single root.** For size two use all pairs consisting of the root and a
different single blocker. For any other size $k$ take residual $k$-conflicts through the root.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
noncomputable def wit {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (b : E) (k : ℕ) : Finset (Finset E) :=
  if k = 2 then ((killers s C M H b).erase b).image fun f => {b,f}
  else (FiniteNibble.residual C M H k).filter (b ∈ ·)

private theorem props {E V : Type*} [DecidableEq E] (s : E → Finset V) (C : Finset (Finset E))
    (M H : Finset E) (b : E) (k : ℕ) {S : Finset E} (h : S ∈ wit s C M H b k) :
    S.card = k ∧ b ∈ S := by
  classical
  unfold wit at h
  split at h
  · rename_i h₂
    obtain ⟨f,hf,rfl⟩ := mem_image.mp h
    exact ⟨(card_pair (mem_erase.mp hf).1.symm).trans h₂.symm,mem_insert_self ..⟩
  · obtain ⟨hr,hb⟩ := mem_filter.mp h
    exact ⟨(mem_filter.mp hr).2.2,hb⟩

private theorem rejected {E V : Type*} [DecidableEq E] (s : E → Finset V) {C : Finset (Finset E)}
    (h₄ : ∀ U ∈ C, U.card = 4) {M H A : Finset E} (hel : Eligible s C M H) (hA : A ⊆ H)
    {b : E} (hb : b ∈ A) (hn : b ∉ accepted s C M A) : ∃ k ∈ ({2,3,4} : Finset ℕ),
    ∃ S ∈ wit s C M H b k, S ⊆ A := by
  classical
  have pair {f : E} (hf : f ∈ A) (hne : b ≠ f) (hk : f ∈ killers s C M H b) :
      ∃ k ∈ ({2,3,4} : Finset ℕ), ∃ S ∈ wit s C M H b k, S ⊆ A := by
    refine ⟨2,by decide,{b,f},?_,insert_subset hb (singleton_subset_iff.mpr hf)⟩
    simp only [wit,ite_true]
    exact mem_image.mpr ⟨f,mem_erase.mpr ⟨hne.symm,hk⟩,rfl⟩
  by_cases ho : ∀ f ∈ A, b ≠ f → Disjoint (s b) (s f)
  · have hit : ¬ ∀ U ∈ C, b ∈ U → ¬ U ⊆ M ∪ A := fun h => hn (mem_filter.mpr ⟨hb,ho,h⟩)
    push Not at hit
    obtain ⟨U,hU,hbU,hsub⟩ := hit
    let S := U \ M
    have hs : S ⊆ A := fun x hx => (mem_union.mp (hsub (mem_sdiff.mp hx).1)).resolve_left
      (mem_sdiff.mp hx).2
    have hbS : b ∈ S := mem_sdiff.mpr ⟨hbU,(hel b (hA hb)).1⟩
    obtain ⟨f,hf,hfm⟩ := not_subset.mp ((hel b (hA hb)).2.2 U hU hbU)
    have hfS : f ∈ S.erase b := mem_erase.mpr ⟨(mem_erase.mp hf).1,
      mem_sdiff.mpr ⟨(mem_erase.mp hf).2,hfm⟩⟩
    have hne := card_pos.mpr (show (S.erase b).Nonempty from ⟨f,hfS⟩)
    have hec := card_erase_of_mem hbS
    have hle : S.card ≤ 4 := (card_le_card (sdiff_subset (t := M))).trans_eq (h₄ U hU)
    have hr : S ∈ FiniteNibble.residual C M H S.card :=
      mem_filter.mpr ⟨mem_image.mpr ⟨U,hU,rfl⟩,hs.trans hA,rfl⟩
    by_cases h₂ : S.card = 2
    · obtain ⟨a,ha⟩ := card_eq_one.mp (show (S.erase b).card = 1 by omega)
      have hmem : a ∈ S.erase b := ha ▸ mem_singleton_self _
      have heq : {b,a} = S := by rw [← ha,insert_erase hbS]
      apply pair (hs (mem_erase.mp hmem).2) (mem_erase.mp hmem).1.symm
      simp only [FiniteNibble.killers,mem_filter]
      exact ⟨hA (hs (mem_erase.mp hmem).2),Or.inr (Or.inr (heq ▸ h₂ ▸ hr))⟩
    · have hgrade : S.card = 3 ∨ S.card = 4 := by omega
      refine ⟨S.card,by simp; tauto,S,?_,hs⟩
      simp only [wit,ite_eq_right h₂,mem_filter]
      exact ⟨hr,hbS⟩
  · push Not at ho
    obtain ⟨f,hf,hne,hov⟩ := ho
    exact pair hf hne (mem_filter.mpr ⟨hA hf, Or.inr (Or.inl hov)⟩)

/- Mismatch witnesses for the no-raw-hit proxy. A rescued root has a rejected active blocker.
A root lost without a raw hit was dummy-deleted or lost to a higher residual conflict. -/
private theorem mismatch {E V : Type*} [DecidableEq E] (s : E → Finset V) {C : Finset (Finset E)}
    (h₄ : ∀ U ∈ C, U.card = 4) {M H A Z : Finset E} (hel : Eligible s C M H) (hA : A ⊆ H)
    {e : E} (he : e ∈ H) :
    let N := accepted s C M A
    let K := killers s C M H e
    ¬ ((e ∈ live s C M H N Z) ↔ Disjoint K A) →
      e ∈ Z ∨ (∃ b ∈ K, ∃ k ∈ ({2,3,4} : Finset ℕ), ∃ S ∈ wit s C M H b k, S ⊆ A) ∨
        ∃ k ∈ ({3,4} : Finset ℕ), ∃ S ∈ wit s C M H e k, S.erase e ⊆ A := by
  classical
  intro N K h
  have hN : N ⊆ A := accepted_subset ..
  by_cases hl : e ∈ live s C M H N Z
  · have hits : ¬ Disjoint K A := fun d => h ⟨fun _ => d,fun _ => hl⟩
    obtain ⟨b,hb,ha⟩ := not_disjoint_iff.mp hits
    have notN := disjoint_left.mp (live_no_hit s C M H N Z hl) hb
    exact Or.inr (Or.inl ⟨b,hb,rejected s h₄ hel hA ha notN⟩)
  · have nohit : Disjoint K A := by
      by_contra hd
      exact h ⟨fun h' => (hl h').elim,fun d => (hd d).elim⟩
    rcases classify_loss s h₄ hel (hN.trans hA) he hl with hz | ⟨b,hb,ha⟩ | h₂ | h₃
    · exact Or.inl hz
    · exact (disjoint_left.mp nohit hb (hN ha)).elim
    · simp only [FiniteNibble.extra,mem_filter] at h₂
      obtain ⟨_,S,hs,hmem,hsub⟩ := h₂
      exact Or.inr (Or.inr ⟨3,by decide,S,mem_filter.mpr ⟨hs,hmem⟩,hsub.trans hN⟩)
    · simp only [FiniteNibble.extra,mem_filter] at h₃
      obtain ⟨_,S,hs,hmem,hsub⟩ := h₃
      exact Or.inr (Or.inr ⟨4,by decide,S,mem_filter.mpr ⟨hs,hmem⟩,hsub.trans hN⟩)

private theorem mass_mono {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    {P R : Ω → Prop} (h : ∀ ω, P ω → R ω) : mass w P ≤ mass w R := by
  classical
  unfold mass
  apply sum_le_sum
  intro ω _
  split
  · rename_i hp; rw [ite_eq_left (h ω hp)]
  · split <;> first | exact hw ω | rfl

private theorem mass_or {Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (P R : Ω → Prop) : mass w (fun ω => P ω ∨ R ω) ≤ mass w P + mass w R := by
  classical
  unfold mass
  rw [← sum_add_distrib]
  exact sum_le_sum fun ω _ => by by_cases p : P ω <;> by_cases r : R ω <;> simp [p,r,hw]

private theorem mass_exists {ι Ω : Type*} [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (I : Finset ι) (P : ι → Ω → Prop) (u : ι → ℝ) (h : ∀ i ∈ I, mass w (P i) ≤ u i) :
    mass w (fun ω => ∃ i ∈ I, P i ω) ≤ ∑ i ∈ I, u i := by
  classical
  calc
    _ ≤ ∑ ω, ∑ i ∈ I, if P i ω then w ω else 0 := by
      unfold mass
      apply sum_le_sum
      intro ω _
      have pos (i : ι) : 0 ≤ (if P i ω then w ω else 0) := by split <;> first | exact hw ω | rfl
      split
      · rename_i hh; obtain ⟨i,hi,hp⟩ := hh
        exact (ite_eq_left (t := w ω) (e := 0) hp).symm.le.trans
          (single_le_sum (fun j _ => pos j) hi)
      · exact sum_nonneg fun i _ => pos i
    _ = ∑ i ∈ I, mass w (P i) := sum_comm
    _ ≤ _ := sum_le_sum h

private theorem realized {E Ω : Type*} [DecidableEq E] [Fintype Ω] (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω)
    (X : Ω → Finset E) (q : ℝ)
    (hlaw : ∀ S : Finset E, (∑ ω, if S ⊆ X ω then w ω else 0) = q ^ S.card)
    (I : Finset (Finset E)) (f : Finset E → Finset E) (k : ℕ) (hk : ∀ S ∈ I, (f S).card = k) :
    mass w (fun ω => ∃ S ∈ I, f S ⊆ X ω) ≤ I.card * q ^ k := by
  have h (S : Finset E) (hS : S ∈ I) : mass w (fun ω => f S ⊆ X ω) ≤ q ^ k := by
    rw [← hk S hS, ← hlaw (f S), mass]
    apply le_of_eq (sum_congr rfl ?_)
    intro ω _
    by_cases hp : f S ⊆ X ω <;> simp [hp]
  simpa using mass_exists w hw I (fun S ω => f S ⊆ X ω) (fun _ => q ^ k) h

/-- **Comparison of actual survival and the single-hit proxy.** In a four-uniform eligible history
let $e$ be available, $A\subseteq H\cap X$ pointwise, and let the finite nonnegative law give
inclusion masses $q^{|T|}$ to $X$. If $0\leq q$, $qD\leq1$, $e$ has at most $D$ single blockers,
and the root and each of those blockers have at most $D^{k-1}$ witnesses for $k=2,3,4$, the
disagreement mass is at most the mass of dummy deletion of $e$ plus $5(qD)^2$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem mismatch_mass {E V Ω : Type*} [DecidableEq E] [Fintype Ω] (s : E → Finset V)
    (C : Finset (Finset E)) (h₄ : ∀ U ∈ C, U.card = 4) (M H : Finset E) (hel : Eligible s C M H)
    (e : E) (he : e ∈ H) (A Z X : Ω → Finset E) (hAH : ∀ ω, A ω ⊆ H) (hAX : ∀ ω, A ω ⊆ X ω)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) {q : ℝ} (hq : 0 ≤ q)
    (hlaw : ∀ U : Finset E, (∑ ω, if U ⊆ X ω then w ω else 0) = q ^ U.card) {D : ℕ}
    (hK : (killers s C M H e).card ≤ D) (hsmall : q * D ≤ 1)
    (hdeg : ∀ b ∈ insert e (killers s C M H e), ∀ k ∈ ({2,3,4} : Finset ℕ),
      (wit s C M H b k).card ≤ D ^ (k - 1)) :
    mass w (fun ω => ¬ ((e ∈ live s C M H (accepted s C M (A ω)) (Z ω)) ↔
        Disjoint (killers s C M H e) (A ω))) ≤ mass w (fun ω => e ∈ Z ω) + 5 * (q * D) ^ 2 := by
  classical
  let K := killers s C M H e
  let W := wit s C M H
  let J : Finset ℕ := {2,3,4}
  let G : Finset ℕ := {3,4}
  let re (b : E) (k : ℕ) (ω : Ω) := ∃ S ∈ W b k, S ⊆ X ω
  let ex (k : ℕ) (ω : Ω) := ∃ S ∈ W e k, S.erase e ⊆ X ω
  let R (ω : Ω) := ∃ b ∈ K, ∃ k ∈ J, re b k ω
  let U (ω : Ω) := ∃ k ∈ G, ex k ω
  have cmp : mass w (fun ω => ¬ ((e ∈ live s C M H (accepted s C M (A ω)) (Z ω)) ↔
      Disjoint K (A ω))) ≤ mass w (fun ω => e ∈ Z ω ∨ R ω ∨ U ω) := by
    apply mass_mono w hw
    intro ω h
    rcases mismatch s h₄ hel (hAH ω) he h with hz | ⟨b,hb,k,hk,S,hS,ss⟩ | ⟨k,hk,S,hS,ss⟩
    · exact Or.inl hz
    · exact Or.inr (Or.inl ⟨b,hb,k,hk,S,hS,ss.trans (hAX ω)⟩)
    · exact Or.inr (Or.inr ⟨k,hk,S,hS,ss.trans (hAX ω)⟩)
  have rb (b : E) (hb : b ∈ K) (k : ℕ) (hk : k ∈ J) :
      mass w (re b k) ≤ (D : ℝ) ^ (k - 1) * q ^ k := by
    refine (realized w hw X q hlaw (W b k) id k (fun S h => (props s C M H b k h).1)).trans ?_
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast hdeg b (mem_insert_of_mem hb) k hk) (by positivity)
  have rsum (b : E) (hb : b ∈ K) : mass w (fun ω => ∃ k ∈ J, re b k ω) ≤
      (D : ℝ) * q ^ 2 + D ^ 2 * q ^ 3 + D ^ 3 * q ^ 4 := by
    refine (mass_exists w hw J (re b) _ (rb b hb)).trans_eq ?_
    norm_num [J,sum_insert]; ring
  have term_pos : 0 ≤ (D : ℝ) * q ^ 2 + D ^ 2 * q ^ 3 + D ^ 3 * q ^ 4 := by positivity
  have rr : mass w R ≤ (q * D) ^ 2 + (q * D) ^ 3 + (q * D) ^ 4 := by
    refine (mass_exists w hw K (fun b ω => ∃ k ∈ J, re b k ω) _ rsum).trans ?_
    simp only [sum_const,nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hK : (K.card : ℝ) ≤ D) term_pos).trans_eq
      (by ring)
  have ub (k : ℕ) (hk : k ∈ G) : mass w (ex k) ≤ (q * D) ^ (k - 1) := by
    have hk' : k ∈ J := mem_insert_of_mem hk
    have ch (S : Finset E) (hS : S ∈ W e k) : (S.erase e).card = k - 1 := by
      have pair := props s C M H e k hS
      rw [card_erase_of_mem pair.2,pair.1]
    refine (realized w hw X q hlaw _ (·.erase e) _ ch).trans ?_
    rw [mul_comm q, mul_pow]
    exact mul_le_mul_of_nonneg_right
      (by exact_mod_cast hdeg e (mem_insert_self ..) k hk') (by positivity)
  have uu : mass w U ≤ (q * D) ^ 2 + (q * D) ^ 3 := by
    refine (mass_exists w hw G ex _ ub).trans_eq ?_
    norm_num [G,sum_insert]
  have all := cmp.trans ((mass_or w hw (fun ω => e ∈ Z ω) (fun ω => R ω ∨ U ω)).trans
    (add_le_add le_rfl ((mass_or w hw R U).trans (add_le_add rr uu))))
  have qd : 0 ≤ q * D := by positivity
  have h3 : (q * D) ^ 3 ≤ (q * D) ^ 2 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hsmall
  have h4 : (q * D) ^ 4 ≤ (q * D) ^ 3 := by
    rw [pow_succ]; exact mul_le_of_le_one_right (by positivity) hsmall
  linarith only [all,h3,h4]

/-- **Comparing intersections of finitely many events.** In a nonnegatively weighted finite space,
if paired predicates disagree with mass at most $u_j$ for each tested index $j$, the absolute
difference between the masses of their two simultaneous events is at most $\sum_j u_j$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem all_compare {ι Ω : Type*} [Fintype Ω] (J : Finset ι) (P R : ι → Ω → Prop)
    (w : Ω → ℝ) (hw : ∀ ω, 0 ≤ w ω) (u : ι → ℝ)
    (hc : ∀ j ∈ J, mass w (fun ω => ¬ (P j ω ↔ R j ω)) ≤ u j) :
    |mass w (fun ω => ∀ j ∈ J, P j ω) - mass w (fun ω => ∀ j ∈ J, R j ω)| ≤ ∑ j ∈ J, u j := by
  classical
  let E (ω : Ω) := ∃ j ∈ J, ¬ (P j ω ↔ R j ω)
  have hE : mass w E ≤ ∑ j ∈ J, u j := mass_exists w hw J _ u hc
  have eq (ω : Ω) (h : ¬ E ω) : (∀ j ∈ J, P j ω) ↔ (∀ j ∈ J, R j ω) := by
    have comp (j : ι) (hj : j ∈ J) : P j ω ↔ R j ω := by
      by_contra hn
      exact h ⟨j,hj,hn⟩
    exact ⟨fun h j hj => (comp j hj).mp (h j hj),fun h j hj => (comp j hj).mpr (h j hj)⟩
  have side (A B : Ω → Prop) (ab : ∀ ω, ¬ E ω → A ω → B ω) :
      mass w A ≤ mass w B + ∑ j ∈ J, u j := by
    refine (mass_mono w hw (R := fun ω => B ω ∨ E ω) ?_).trans
      ((mass_or w hw B E).trans (add_le_add le_rfl hE))
    intro ω hA
    by_cases he : E ω
    · exact Or.inr he
    · exact Or.inl (ab ω he hA)
  have forward := side _ _ (fun ω he => (eq ω he).mp)
  have backward := side _ _ (fun ω he => (eq ω he).mpr)
  rw [abs_le]
  constructor <;> linarith only [forward,backward]

/-- **A rejected activation has a completed witness.** In an eligible history of a four-uniform
system with $A\subseteq H$, every activated but unaccepted $b$ belongs to a witness of size two,
three or four contained in $A$.

Source: [F. Joos and D. Mubayi, *Ramsey theory constructions from hypergraph matchings*
(§2, conflict systems and Theorem 2.1)][joosMubayi2024] for the application; the formulation here is
derived. -/
theorem rejection_witness {E V : Type*} [DecidableEq E] (s : E → Finset V)
    {C : Finset (Finset E)} (h₄ : ∀ U ∈ C, U.card = 4) {M H A : Finset E}
    (hel : Eligible s C M H) (hA : A ⊆ H) {b : E} (hb : b ∈ A) (hn : b ∉ accepted s C M A) :
    ∃ k ∈ ({2,3,4} : Finset ℕ), ∃ S ∈ wit s C M H b k, S ⊆ A :=
  rejected s h₄ hel hA hb hn

end SurvivalProxy

attribute [inherit_doc SurvivalProxy.wit] SurvivalProxy.wit.eq_1

end FourFiveColouring
