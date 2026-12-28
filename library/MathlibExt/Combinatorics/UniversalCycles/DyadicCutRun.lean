/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.UniversalCycles.CohortSchedule
import Mathlib.Tactic.Ring

/-!
# Executing all four grandchild cohorts on an equitable binary tree
-/

namespace MathlibExt.Combinatorics.UniversalCycles

private theorem coarse {V : Type*} (S : Finset V) (num : V → ℕ) (a j l b : ℕ) (le : j ≤ l) :
    dyadicBlock S num (a+l) (b % (2^(a+l))) ⊆ dyadicBlock S num (a+j) (b % (2^(a+j))) := by
  have bound := Nat.add_le_add_left le a
  have h := dyadic_ancestor S num bound (b % (2^(a+l)))
  rwa [Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 bound)] at h

private theorem up (n q : ℕ) (qp : 0 < q) : (n+q-1)/q ≤ n/q+1 :=
  (Nat.div_le_div_right (Nat.sub_le ..)).trans_eq (Nat.add_div_right _ qp)

private theorem pop {p n b q : ℕ} (qp : 0 < q) (small : p ≤ b * n) : p/q ≤ b*(n/q+1) := by
  have lim : n < (n/q+1)*q := (Nat.div_lt_iff_lt_mul qp).mp (Nat.lt_succ_self _)
  apply Nat.div_le_of_le_mul; exact small.trans ((Nat.mul_le_mul_left b lim.le).trans_eq (by ring))

/-- **Executing an equitable dyadic hierarchy from its original holes.** Fix $r>0$ and an owner
factor $b$. There is a denominator $d>0$ such that for each $t>0$ there are $u\ge t$ and $N>0$
with the following property. Suppose $|Y|\ge2^{L+2}N$, $|P|\le b|Y|$, and the distinct tags of
owners in $P$ lie outside $Y$. Through depth $L+2$ each vertex block has a floor or ceiling share
of $Y$, and each owner cohort has at most a ceiling share of $P$. For every active grandchild
cohort with parent block $B$, suppose at most $\lfloor |B|/(2d)\rfloor$ original hole cones
contain any given $r$-set. All $L$ stages then have a single run on the evolving host with local
row cap $\lfloor |B|/u\rfloor$, using the child minus its protected grandchild as filling pool.
Cohorts may be empty.

Source: [S. Glock, D. Kühn, A. Lo and D. Osthus, *The existence of designs via iterative
absorption: hypergraph $F$-designs for arbitrary $F$* (abstract, design and absorption framework;
here: vortices; executing the binary cohort schedule)][glockKuhnLoOsthus2023]. -/
public theorem run_equitable_tree (r b : ℕ) (hr : 0 < r) : ∃ d : ℕ, 0 < d ∧ ∀ t > 0,
    ∃ u N : ℕ, t ≤ u ∧ 0 < N ∧ ∀ (I W : Type) [DecidableEq W] (L : ℕ) (Y : Finset W)
      (P : Finset I) (num : W → ℕ) (key : I → ℕ) (x : I ↪ W) (orig : Finset (Finset W)),
      let stage := fun j ↦ if j < L then (Finset.range (2^(j+2))).image (Prod.mk j) else ∅
      let A := fun (i : ℕ × ℕ) ↦ dyadicBlock P key (i.1+2) i.2
      let B := fun (i : ℕ × ℕ) z ↦ dyadicBlock Y num (i.1+z) (i.2 % (2^(i.1+z)))
      2^(L+2)*N ≤ Y.card → P.card ≤ b*Y.card → (∀ i ∈ P, x i ∉ Y) →
      (∀ l ≤ L+2, ∀ h < 2^l, Y.card/(2^l) ≤ (dyadicBlock Y num l h).card ∧
        (dyadicBlock Y num l h).card ≤ (Y.card+2^l-1)/(2^l) ∧ (dyadicBlock P key l h).card ≤
          (P.card+2^l-1)/(2^l)) → (∀ j, ∀ i ∈ stage j, ∀ s : Finset W, s.card = r →
            ((cohortCones r x (A i) (B i 0) \ orig).filter (s ⊆ ·)).card ≤ (B i 0).card/(2*d)) →
      CohortCutRun r u L stage (fun i ↦ B i 0) (fun i ↦ B i 1)
        (fun i ↦ B i 1 \ B i 2) A x orig := by
  classical
  obtain ⟨d,dp,cuts⟩ := run_cohort_cuts r 4 (2*b+1) 8 4 hr (by decide) (by decide)
  refine ⟨d,dp,fun t ht ↦ ?_⟩; obtain ⟨u,N,tu,np,run⟩ := cuts t ht
  refine ⟨u,max N 4,tu,np.trans_le (le_max_left ..),?_⟩
  intro I W dw L Y P num key x orig stage A B big owners outside balance holes
  obtain ⟨dis,parent,guard⟩ := dyadic_cohort_geometry r L Y num P key x outside
  have read {i : ℕ × ℕ} {j} (hi : i ∈ stage j) : j < L ∧ i.1 = j ∧ i.2 < 2^(j+2) := by
    by_cases lt : j < L
    · obtain ⟨k,hk,eq⟩ := Finset.mem_image.mp (show i ∈ (Finset.range (2^(j+2))).image (Prod.mk j)
        by simpa only [stage,ite_eq_left lt] using hi)
      subst i; exact ⟨lt,rfl,Finset.mem_range.mp hk⟩
    · simp [stage,lt] at hi
  have band (i : ℕ × ℕ) (z : ℕ) (small : i.1+z ≤ L+2) : Y.card/2^(i.1+z) ≤ (B i z).card ∧
      (B i z).card ≤ Y.card/2^(i.1+z)+1 := by
    have pos : 0 < 2^(i.1+z) := Nat.pow_pos (by decide)
    have h := balance _ small _ (Nat.mod_lt i.2 pos)
    exact ⟨h.1,h.2.1.trans (up _ _ pos)⟩
  have rooms (i : ℕ × ℕ) (lev : i.1 < L) : N ≤ (B i 0).card ∧ (B i 0).card ≤ 4*(B i 1).card ∧
      (B i 0).card ≤ 4*((B i 0).card - (B i 1).card) ∧
        (B i 0).card ≤ 8*((B i 1).card - (B i 2).card) := by
    let q := Y.card/(2^i.1)
    have pair := band i 0 (by omega); simp only [Nat.add_zero] at pair
    have half := band i 1 (by omega); have quarter := band i 2 (by omega)
    have e1 : Y.card/2^(i.1+1) = q/2 := by rw [pow_succ,← Nat.div_div_eq_div_mul]
    have e2 : Y.card/2^(i.1+2) = (q/2)/2 := by rw [pow_succ,← Nat.div_div_eq_div_mul,e1]
    rw [e1] at half; rw [e2] at quarter
    have mn : max N 4 ≤ Y.card/2^(i.1+2) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).mpr
      ((Nat.mul_comm ..) ▸ (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega :
        i.1+2 ≤ L+2))).trans big)
    rw [e2] at mn; change q ≤ _ ∧ _ ≤ q+1 at pair; omega
  have included (i : ℕ × ℕ) {j l : ℕ} (le : j ≤ l) : B i l ⊆ B i j := coarse Y num _ _ _ _ le
  apply run (ℕ × ℕ) I W L stage (fun i ↦ B i 0) (fun i ↦ B i 1) (fun i ↦ B i 2)
    (fun i ↦ B i 1 \ B i 2) A x orig (fun i ↦ ⟨included i (by decide),included i (by decide)⟩) dis
    _ guard _ holes
  · intro j i hi; obtain ⟨pIn,subset⟩ := parent j i hi
    let p := (j,i.2 % (2^(j+2)))
    refine ⟨p,pIn,subset,?_⟩
    have same : B p 1 = B i 0 := by
      dsimp only [B,p]; rw [(read hi).2.1,Nat.add_zero,Nat.mod_mod_of_dvd _
        (pow_dvd_pow 2 (by omega : j+1 ≤ j+2))]
    rw [← same]; exact (rooms p (by change j < L; have lt := (read hi).1; omega)).2.1
  · intro j i hi; obtain ⟨lt,ij,idx⟩ := read hi
    obtain ⟨atLeast,half,side,pool⟩ := rooms i (ij ▸ lt)
    have pos : 0 < 2^(j+2) := Nat.pow_pos (by decide)
    have few := ((balance (j+2) (by omega) i.2 idx).2.2.trans (up _ _ pos)).trans
      (Nat.add_le_add_right (pop pos owners) 1)
    have base := (band i 0 (by omega)).1
    have den : 2^j ≤ 2^(j+2) := Nat.pow_le_pow_right (by decide) (by omega)
    have divLe : Y.card/2^(j+2) ≤ Y.card/2^j := Nat.div_le_div_left den (Nat.pow_pos (by decide))
    have small := divLe.trans
      (show Y.card/2^j ≤ (B i 0).card by simpa only [Nat.add_zero,ij] using base)
    refine ⟨atLeast,?_,fun z hz hit ↦ outside z (Finset.mem_filter.mp hz).1
      (Finset.mem_filter.mp hit).1,Finset.sdiff_subset,?_,half,?_,Finset.sdiff_disjoint.symm⟩
    · change (dyadicBlock P key (i.1+2) i.2).card ≤ _; rw [ij]; apply few.trans
      have bound := Nat.mul_le_mul_left b (show Y.card/2^(j+2)+1 ≤ 2*(B i 0).card by omega)
      rw [Nat.add_mul,Nat.one_mul]; rw [show b*(2*(B i 0).card) = 2*b*(B i 0).card by ring] at bound
      omega
    · rwa [Finset.card_sdiff_of_subset (included i (by decide : 1 ≤ 2))]
    · rwa [Finset.card_sdiff_of_subset (included i (by decide : 0 ≤ 1))]

end MathlibExt.Combinatorics.UniversalCycles
