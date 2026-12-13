/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Rotate
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Worst missed boundary in a repeated-trial tour

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan discusses success amplification by repetition. This schedule model
allows precisely one boundary at which the latent failure rate is not renewed.
-/

@[expose] public section
namespace MathlibExt.Probability.MissedRestartCyclicBottleneck
open Finset

/-- **Failure multiplier when two neighboring trial blocks share a latent rate.**
At each intended restart the environment is either slow or fast with fast-to-slow
odds $r>0$. Let $0<p\le1$ and $0<q<1$. Given the environment draws, all trials are
independent, with failure probability $p$ in the slow environment and $qp$ in the fast one.
Joining blocks of lengths $i,j$ replaces two independent environment draws by
one. Divide the resulting failure probability by the intended one; the common
slow failure factor cancels. Zero block lengths have multiplier one.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan considers repetitions for reducing error. The two-rate environment and
undetected missing restart are added here. -/
noncomputable def fee (r q : ℝ) (i j : ℕ) :=
  (1+r)*(1+r*q^(i+j))/((1+r*q^i)*(1+r*q^j))

private theorem isotone (r q : ℝ) (pr : 0 < r) (pq : q ∈ Set.Ioo (0 : ℝ) 1)
    {i j u v : ℕ} (iu : i ≤ u) (jv : j ≤ v) : fee r q i j ≤ fee r q u v := by
  let z := fun k : ℕ ↦ (1-q^k)/(1+r*q^k)
  have pd (k : ℕ) : 0<1+r*q^k := by have := pq.1; positivity
  have nn k : 0≤z k := div_nonneg (sub_nonneg.mpr (pow_le_one₀ pq.1.le pq.2.le)) (pd k).le
  have inc : Monotone z := by
    intro a b h; apply (div_le_div_iff₀ (pd a) (pd b)).mpr
    have e := pow_le_pow_of_le_one pq.1.le pq.2.le h
    nlinarith only [e,mul_le_mul_of_nonneg_left e pr.le]
  have expr (a b : ℕ) : fee r q a b=1+r*(z a*z b) := by
    simp only [fee,z,pow_add]; field_simp [(pd a).ne',(pd b).ne']; ring
  rw [expr,expr]; apply add_le_add le_rfl
  exact mul_le_mul_of_nonneg_left (mul_le_mul (inc iu) (inc jv) (nn j) (nn u)) pr.le

private theorem escapes {m : ℕ} (f g : Equiv.Perm (Fin (m + 2)))
    (tour : ∀ i, ∃ k : ℕ, ((g.trans f.symm)^[k]) 0 = i) (j : Fin (m + 1)) :
    ∃ i≤j.castSucc, j.succ≤f i ∨ j.succ≤g i := by
  classical
  by_contra! bad
  let P := univ.filter fun i : Fin (m+2) ↦ i≤j.castSucc
  have mem (i : Fin (m+2)) : i∈P ↔ i≤j.castSucc := by simp [P]
  have lt_iff (i : Fin (m+2)) : i<j.succ ↔ i≤j.castSucc := by
    change i.val<j.val+1 ↔ i.val≤j.val; omega
  have closed : P.image f=P := by
    apply eq_of_subset_of_card_le _ (card_image_of_injective P f.injective).ge
    intro i hi; obtain ⟨a,ha,rfl⟩ := mem_image.mp hi
    exact (mem _).mpr ((lt_iff _).mp (bad a ((mem _).mp ha)).1)
  have step i (hi : i∈P) : (g.trans f.symm) i∈P := by
    have gi := (mem _).mpr ((lt_iff _).mp (bad i ((mem _).mp hi)).2)
    rw [←closed] at gi; obtain ⟨a,ha,e⟩ := mem_image.mp gi
    simpa [Equiv.trans_apply,←e] using ha
  have initial (k : ℕ) : ((g.trans f.symm)^[k]) 0∈P := by
    induction k with
    | zero => exact (mem _).mpr (Fin.zero_le _)
    | succ k ih => rw [Function.iterate_succ_apply']; exact step _ ih
  obtain ⟨k,h⟩ := tour j.succ
  have e := initial k; rw [h,mem] at e
  exact (show j.castSucc < j.succ from Fin.castSucc_lt_succ).not_ge e

/-- **A staggered single tour attains every necessary prefix bound simultaneously.**
Take $m+2$ blocks of each kind. Index the first bank in decreasing length and
its neighbors in increasing length, allowing ties and zero lengths. A design
has two bijective neighbor assignments; following the second and then the
inverse first assignment must reach every first-bank index from zero. The
identity and the cyclic successor attain a real cap exactly when some such
design does: the cap must cover index $j$ paired with neighbor $j+1$ for
every nonlast $j$. This prices one missed boundary, not several simultaneous
failures. Disconnected double matchings are not allowable tours.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.2.3, pp. 22–23. Vadhan analyzes repetition of trials. The connected alternating schedule and
its sharp worst shared-environment factor form a different design question. -/
theorem stagger (m : ℕ) (long short : Fin (m + 2) → ℕ) (down : Antitone long)
    (up : Monotone short) (r q : ℝ) (pr : 0 < r) (pq : q ∈ Set.Ioo (0 : ℝ) 1) (cap : ℝ) :
    let quote := fun (i j : Fin (m+2)) ↦ fee r q (long i) (short j)
    let safe := fun (f g : Equiv.Perm (Fin (m+2))) ↦
      (∀ i,∃ k : ℕ,((g.trans f.symm)^[k]) 0=i) ∧ ∀ i,quote i (f i)≤cap ∧ quote i (g i)≤cap
    let cuts := ∀ j : Fin (m+1),quote j.castSucc j.succ≤cap
    ((∃ f g,safe f g) ↔ cuts) ∧ (safe (Equiv.refl _) (finRotate (m+2)) ↔ cuts) := by
  intro quote safe cuts
  have lower (f g) (h : safe f g) : cuts := by
    intro j; obtain ⟨i,ij,hi⟩ := escapes f g h.1 j; rcases hi with h1|h2
    · exact (isotone r q pr pq (down ij) (up h1)).trans (h.2 i).1
    · exact (isotone r q pr pq (down ij) (up h2)).trans (h.2 i).2
  have attained (h : cuts) : safe (Equiv.refl _) (finRotate (m+2)) := by
    constructor
    · intro i; refine ⟨i.val,?_⟩
      have walk (k : ℕ) (hk : k<m+2) : ((finRotate (m+2))^[k]) 0=⟨k,hk⟩ := by
        induction k with
        | zero => rfl
        | succ k ih =>
          rw [Function.iterate_succ_apply',ih (by omega),finRotate_apply]; apply Fin.ext
          have ne : (⟨k, by omega⟩ : Fin (m+2)) ≠ Fin.last (m+1) := by
            intro eq; have e := congrArg Fin.val eq; simp at e; omega
          rw [Fin.val_add_one, ite_eq_right ne]
      simpa only [Equiv.refl_symm,Equiv.trans_refl] using walk i.val i.isLt
    · intro i; change quote i i≤cap ∧ quote i (finRotate _ i)≤cap
      by_cases last : i=Fin.last (m+1)
      · subst i; let j := Fin.last m
        have bound := h j; have eq : j.succ=Fin.last (m+1) := rfl
        have d := down ((show j.castSucc < j.succ by exact Fin.castSucc_lt_succ)).le
        exact ⟨(isotone r q pr pq d le_rfl).trans bound,
          (isotone r q pr pq d (up (Fin.le_last _))).trans bound⟩
      · have small : i.val<m+1 := by
          have v := i.isLt; by_contra! e; apply last; exact Fin.ext (by change i.val=m+1; omega)
        let j : Fin (m+1) := ⟨i.val,small⟩; have eq : i=j.castSucc := rfl
        have next : finRotate (m+2) i=j.succ := by
          apply Fin.ext; rw [finRotate_apply,Fin.val_add_one,ite_eq_right last]; rfl
        have lt : i < j.succ := eq ▸ Fin.castSucc_lt_succ
        exact ⟨(isotone r q pr pq le_rfl (up lt.le)).trans (h j), by rw [next,eq]; exact h j⟩
  exact ⟨⟨fun ⟨f,g,h⟩ ↦ lower f g h,fun h ↦ ⟨_,_,attained h⟩⟩,⟨lower _ _,attained⟩⟩

end MathlibExt.Probability.MissedRestartCyclicBottleneck
