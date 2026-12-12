/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.NumberTheory.Harmonic.Defs
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Sort
import Mathlib.Tactic

/-!
# The continuous Box game

Maker moves first. A state records the surviving labels and their remaining capacities. Maker
can split a real budget across those labels; reaching a capacity ends the game before Breaker
can respond. Otherwise Breaker discards one survivor and the other deficits carry over.

Source: Dan Hefetz, Michael Krivelevich, Miloš Stojaković and Tibor Szabó, [*Continuous Box game*](https://www.tau.ac.il/~krivelev/BoxGame.pdf), manuscript of February 16, 2011, §§1–2, Theorem 1.2 (continuous game and criterion).
-/

@[expose] public section

namespace MathlibExt.GameTheory.ContinuousBox

open Finset

variable {ι : Type*} [DecidableEq ι]

/-- **Maker can force a win.** On the live set $S$ choose nonnegative weights totaling $m$.
Win immediately upon meeting any remaining capacity. Failing that, continue successfully for
each possible choice of a single box for Breaker to destroy. No boxes means no win.

Source: Hefetz et al., [*Continuous Box game*](https://www.tau.ac.il/~krivelev/BoxGame.pdf), February 16, 2011, §1 (rules before Theorem 1.2); the finite-depth strategy predicate is used here. -/
def Wins (m : ℝ) (S : Finset ι) (a : ι → ℝ) : Prop :=
  S.Nonempty ∧ ∃ d : ι → ℝ, (∀ i ∈ S, 0 ≤ d i) ∧ ∑ i ∈ S, d i = m ∧
    ((∃ i ∈ S, a i ≤ d i) ∨ ∀ i (_hi : i ∈ S), Wins m (S.erase i) (a - d))
termination_by S.card
decreasing_by exact card_erase_lt_of_mem _hi

private abbrev cap (m : ℝ) (k : ℕ) := m * (harmonic k : ℝ)
private abbrev base (m : ℝ) (s : ℕ) := ∑ j ∈ range s, cap m j

private lemma cap_mono {m : ℝ} (hm : 0 ≤ m) : Monotone (cap m) := by
  apply monotone_nat_of_le_succ
  intro n
  apply mul_le_mul_of_nonneg_left _ hm
  exact_mod_cast (show harmonic n ≤ harmonic (n + 1) by
    rw [harmonic_succ]; exact le_add_of_nonneg_right (by positivity))

private lemma budget_id (m : ℝ) (k : ℕ) : (k : ℝ) * cap m k = k * m + base m k := by
  induction k with
  | zero => simp [base]
  | succ k ih =>
    simp only [base, sum_range_succ, Nat.cast_succ, cap, harmonic_succ, Rat.cast_add,
      Rat.cast_inv, Rat.cast_natCast] at *
    have h : (k + 1 : ℝ) * (k + 1 : ℝ)⁻¹ = 1 := mul_inv_cancel₀ (by positivity)
    linear_combination ih + m * h

private lemma base_growth {m : ℝ} (hm : 0 ≤ m) {s t k : ℕ} (hst : s ≤ t) (ht : t ≤ k + 1) :
    base m t ≤ base m s + ((t : ℝ) - s) * cap m k := by
  induction t, hst using Nat.le_induction with
  | base => simp
  | succ j _ ih =>
    have hj : j ≤ k := by omega
    have h := ih (by omega)
    rw [show base m (j+1) = base m j + cap m j from sum_range_succ ..]
    push_cast
    linarith [cap_mono hm hj]

-- The condition on all subfamilies avoids sorting again after Breaker has removed a label.
private def good (m : ℝ) (a : ι → ℝ) (s : Finset ι) : Prop :=
  ∀ u ⊆ s, ∑ i ∈ u, a i ≤ s.card * m + base m u.card

omit [DecidableEq ι] in
private lemma cap_good {m : ℝ} (hm : 0 ≤ m) {s : Finset ι} {a : ι → ℝ}
    (h : ∀ i ∈ s, a i ≤ cap m s.card) : good m a s := by
  intro u hu
  have hg := base_growth hm (card_le_card hu) (Nat.le_succ s.card)
  have hid := budget_id m s.card
  calc
    _ ≤ ∑ _i ∈ u, cap m s.card := sum_le_sum fun i hi => h i (hu hi)
    _ = (u.card : ℝ) * cap m s.card := by simp
    _ ≤ _ := by linarith

omit [DecidableEq ι] in
private lemma one_good {m : ℝ} (hm : 0 ≤ m) {a : ι → ℝ} {i : ι} (hi : a i ≤ m) :
    good m a {i} := by
  intro u hu
  rcases subset_singleton_iff.mp hu with rfl | rfl
  · simpa [base, cap] using hm
  · simpa [base, cap] using hi

-- Reinsert a smallest residual box. For a proper subfamily containing it, substitute an
-- unused member of s; for the whole family, bound the reinserted box by the mean on s.
private lemma restore {m : ℝ} {a : ι → ℝ} {s : Finset ι} (hs : s.Nonempty)
    (hg : good m a s) {j : ι} (hj : j ∉ s) (hjmin : ∀ i ∈ s, a j ≤ a i) :
    ∀ u ⊆ insert j s, ∑ i ∈ u, a i ≤ s.card * m + base m u.card := by
  intro u hu
  by_cases hj' : j ∈ u
  · by_cases hsu : s ⊆ u
    · have e : u = insert j s := Subset.antisymm hu (insert_subset hj' hsu)
      subst u
      have hjavg : a j ≤ cap m s.card := by
        have h := sum_le_sum (s := s) (fun i hi => hjmin i hi)
        simp only [sum_const, nsmul_eq_mul] at h
        have hle := h.trans (hg s Subset.rfl)
        rw [← budget_id] at hle
        exact le_of_mul_le_mul_left hle (by exact_mod_cast hs.card_pos)
      rw [sum_insert hj, card_insert_of_notMem hj,
        show base m (s.card + 1) = _ from sum_range_succ ..]
      linarith [hg s Subset.rfl]
    · obtain ⟨i, his, hiu⟩ := not_subset.mp hsu
      have he : u.erase j ⊆ s := by
        intro x hx
        exact (mem_insert.mp (hu (mem_erase.mp hx).2)).resolve_left (mem_erase.mp hx).1
      have hi' : i ∉ u.erase j := fun h => hiu (mem_erase.mp h).2
      have h := hg (insert i (u.erase j)) (insert_subset his he)
      have hcard : (u.erase j).card + 1 = u.card := card_erase_add_one hj'
      rw [sum_insert hi', card_insert_of_notMem hi', hcard] at h
      linarith [sum_erase_add u a hj', hjmin i his]
  · exact hg u (fun x hx => (mem_insert.mp (hu hx)).resolve_left (fun e => hj' (e ▸ hx)))

private theorem necessary {m : ℝ} (hm : 0 < m) (S : Finset ι) (a : ι → ℝ) (hw : Wins m S a) :
    ∃ s ⊆ S, s.Nonempty ∧ good m a s := by
  rw [Wins] at hw
  obtain ⟨hS, d, hd, hsum, hend | hcont⟩ := hw
  · obtain ⟨i, hi, h⟩ := hend
    have hdm : d i ≤ m := hsum ▸ single_le_sum hd hi
    exact ⟨{i}, singleton_subset_iff.mpr hi, singleton_nonempty _, one_good hm.le (h.trans hdm)⟩
  · obtain ⟨j, hj, hmin⟩ := S.exists_min_image (a - d) hS
    obtain ⟨s, hs, hne, hg⟩ := necessary hm _ _ (hcont j hj)
    have hj' : j ∉ s := fun h => (mem_erase.mp (hs h)).1 rfl
    have hsub := insert_subset hj (hs.trans (erase_subset ..))
    refine ⟨insert j s, hsub, insert_nonempty .., fun u hu => ?_⟩
    have h := restore hne hg hj' (fun i hi => hmin i ((hs.trans (erase_subset ..)) hi)) u hu
    have hd' := (sum_le_sum_of_subset_of_nonneg (hu.trans hsub)
      (fun i hi _ => hd i hi)).trans_eq hsum
    simp only [Pi.sub_apply, sum_sub_distrib] at h
    rw [card_insert_of_notMem hj', Nat.cast_add_one]; linarith
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hj

-- At level L, either cap every targeted box at L or spend the entire budget above L.
omit [DecidableEq ι] in
private lemma allocate {m : ℝ} (hm : 0 < m) (s : Finset ι) (hs : s.Nonempty) (a : ι → ℝ) (L : ℝ) :
    ∃ d : ι → ℝ, (∀ i, 0 ≤ d i) ∧ (∀ i ∉ s, d i = 0) ∧ ∑ i ∈ s, d i = m ∧
      ((∀ i ∈ s, a i - d i ≤ L) ∨ ∀ i ∈ s, 0 < d i → L ≤ a i - d i) := by
  classical
  let e i := max (a i - L) 0
  let W := ∑ i ∈ s, e i
  have he i : 0 ≤ e i := le_max_right ..
  by_cases h : W ≤ m
  · obtain ⟨j, hj⟩ := hs
    let d i := if i ∈ s then e i + (if i = j then m - W else 0) else 0
    refine ⟨d, fun i => ?_, fun i hi => by simp [d, hi], ?_, Or.inl (fun i hi => ?_)⟩
    · dsimp [d]; split_ifs <;> positivity
    · calc
        _ = ∑ i ∈ s, (e i + if i = j then m-W else 0) := sum_congr rfl fun i hi => by simp [d, hi]
        _ = m := by rw [sum_add_distrib, sum_ite_eq', ite_eq_left hj]; change W + (m-W) = m; ring
    · have hle : a i - L ≤ e i := le_max_left ..
      simp only [d, ite_eq_left hi]; split_ifs <;> linarith
  · let d i := if i ∈ s then m / W * e i else 0
    have hw : 0 < W := hm.trans (lt_of_not_ge h)
    have hq : m / W ≤ 1 := (div_le_one hw).mpr (le_of_not_ge h)
    refine ⟨d, fun i => ?_, fun i hi => by simp [d, hi], ?_, Or.inr (fun i hi hp => ?_)⟩
    · dsimp [d]; split_ifs <;> positivity
    · calc
        _ = ∑ i ∈ s, m/W * e i := sum_congr rfl fun i hi => by simp [d, hi]
        _ = m := by rw [← mul_sum]; exact div_mul_cancel₀ _ hw.ne'
    · rw [show d i = m/W * e i by simp [d, hi]] at hp ⊢
      have hep : 0 < e i := pos_of_mul_pos_right hp (div_nonneg hm.le hw.le)
      have hei : e i = a i - L := max_eq_left (by dsimp [e] at hep; grind)
      have hle := mul_le_mul_of_nonneg_right hq (he i)
      rw [one_mul] at hle
      linarith

private theorem sufficient {m : ℝ} (hm : 0 < m) (S : Finset ι) (a : ι → ℝ)
    (s : Finset ι) (hs : s ⊆ S) (hne : s.Nonempty) (hg : good m a s) : Wins m S a := by
  classical
  let k := s.card - 1
  obtain ⟨d, hd, hzero, hsum, hcap⟩ := allocate hm s hne a (cap m k)
  have hspend : ∑ i ∈ S, d i = m := (sum_subset hs (fun i _ hi => hzero i hi)).symm.trans hsum
  rw [Wins]
  refine ⟨hne.mono hs, d, fun i _ => hd i, hspend, ?_⟩
  by_cases hit : ∃ i ∈ S, a i ≤ d i
  · exact Or.inl hit
  · right
    intro j hj
    obtain ⟨r, hr⟩ : ∃ r ∈ s, j ∈ s → r = j := by
      by_cases h : j ∈ s
      · exact ⟨j, h, fun _ => rfl⟩
      · obtain ⟨r, hr⟩ := hne; exact ⟨r, hr, fun hj => (h hj).elim⟩
    obtain ⟨hrs, he⟩ := hr
    have ht : s.erase r ⊆ S.erase j := by
      intro x hx; obtain ⟨hxr, hxs⟩ := mem_erase.mp hx
      exact mem_erase.mpr ⟨fun ex => hxr (ex.trans (he (ex ▸ hxs)).symm), hs hxs⟩
    have hcard : (s.erase r).card = k := card_erase_of_mem hrs
    have hk : s.card = k+1 := (card_erase_add_one hrs).symm.trans (congrArg (· + 1) hcard)
    have hne' : (s.erase r).Nonempty := by
      by_contra! hz
      have hr' : s = {r} := by simpa [hz] using (insert_erase hrs).symm
      have h : a r ≤ m := by simpa [hr', base, cap] using hg s Subset.rfl
      have h' : d r = m := by simpa [hr'] using hsum
      exact hit ⟨r, hs hrs, h'.symm ▸ h⟩
    apply sufficient hm _ _ _ ht hne'
    rcases hcap with hcap | hlarge
    · apply cap_good hm.le
      intro i hi; rw [hcard]; exact hcap i (mem_erase.mp hi).2
    · intro u hu
      -- Charge the whole budget to u together with the boxes funded outside u. Each such
      -- additional box retains at least the marginal increase in the harmonic allowance.
      let b := (s \ u).filter (fun i => 0 < d i)
      have hbs : b ⊆ s := (filter_subset ..).trans sdiff_subset
      have hdis : Disjoint u b := disjoint_left.mpr fun i hi hb =>
        (mem_sdiff.mp (mem_filter.mp hb).1).2 hi
      have hus : u ⊆ s := hu.trans (erase_subset ..)
      have h := hg (u ∪ b) (union_subset hus hbs)
      have hgrow := base_growth hm.le (card_le_card (subset_union_left (s₂ := b) (s₁ := u)))
        ((card_le_card (union_subset hus hbs)).trans_eq hk)
      have hb : (b.card : ℝ) * cap m k ≤ ∑ i ∈ b, (a i - d i) := calc
        _ = ∑ _i ∈ b, cap m k := by simp
        _ ≤ _ := sum_le_sum fun i hi => hlarge i (hbs hi) (mem_filter.mp hi).2
      have hsum' : ∑ i ∈ u ∪ b, d i = m := (sum_subset (f := d) (union_subset hus hbs) (by
        intro i hi hn
        by_contra h0
        have hiu : i ∉ u := fun e => hn (mem_union_left _ e)
        exact hn (mem_union_right _ (mem_filter.mpr
          ⟨mem_sdiff.mpr ⟨hi, hiu⟩, (hd i).lt_of_ne (Ne.symm h0)⟩)))).trans hsum
      rw [sum_union hdis, card_union_of_disjoint hdis] at h
      rw [sum_union hdis] at hsum'
      rw [card_union_of_disjoint hdis, Nat.cast_add] at hgrow
      rw [hk, Nat.cast_add_one] at h
      rw [sum_sub_distrib] at hb
      rw [hcard, Pi.sub_def, sum_sub_distrib]
      linarith
termination_by S.card
decreasing_by exact card_erase_lt_of_mem hj

-- A decreasing sequence has positive part concentrated on an initial segment. Thus a bound
-- on its positive-part sum is equivalent to bounding all its prefix sums.
private lemma pos_sum_iff (f : ℕ → ℝ) (t : ℕ) (B : ℝ) (hf : AntitoneOn f (range t : Set ℕ)) :
    (∑ i ∈ range t, max (f i) 0) ≤ B ↔ ∀ k ≤ t, ∑ i ∈ range k, f i ≤ B := by
  constructor
  · intro h k hk
    refine (sum_le_sum (s := range k) (fun i _ => le_max_left (f i) 0)).trans ?_
    exact (sum_le_sum_of_subset_of_nonneg (range_subset_range.mpr hk)
      (fun _ _ _ => le_max_right ..)).trans h
  · intro h
    induction t with
    | zero => simpa using h 0 le_rfl
    | succ t ih =>
      by_cases hp : 0 ≤ f t
      · apply le_trans _ (h _ le_rfl)
        apply sum_le_sum; intro i hi
        exact max_le (le_refl _) (hp.trans (hf hi (mem_range.mpr (Nat.lt_succ_self _))
          (Nat.le_of_lt_succ (mem_range.mp hi))))
      · rw [sum_range_succ, max_eq_right (le_of_not_ge hp), add_zero]
        exact ih (hf.mono (range_subset_range.mpr (Nat.le_succ t))) (fun k hk => h k (by omega))

-- Bounds on the sorted indices of any k-element subfamily of {0,...,n-1}.
private lemma rank_bounds {k n : ℕ} (e : Fin k ↪o ℕ) (he : ∀ i, e i < n) :
    ∀ i, i.val ≤ e i ∧ e i + k ≤ n + i.val := by
  cases k with
  | zero => exact fun i => i.elim0
  | succ k =>
    have hlo (i : Fin (k + 1)) : i.val ≤ e i := by
      induction i using Fin.induction with
      | zero => exact Nat.zero_le _
      | succ j ih =>
        have h := e.strictMono j.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
    have hhi (i : Fin (k + 1)) : e i + (k + 1) ≤ n + i.val := by
      induction i using Fin.reverseInduction with
      | last => have h := he (Fin.last k); simp only [Fin.val_last]; omega
      | cast j ih =>
        have h := e.strictMono j.castSucc_lt_succ
        simp only [Fin.val_succ, Fin.val_castSucc] at *; omega
    exact fun i => ⟨hlo i, hhi i⟩

private lemma prefix_bound {m : ℝ} {a : ℕ → ℝ} {s : Finset ℕ} {n : ℕ}
    (hs : s ⊆ range n) (ha : MonotoneOn a (range n : Set ℕ)) (hg : good m a s)
    (k : ℕ) (hk : k ≤ s.card) :
    ∑ j ∈ range k, a (s.card - 1 - j) ≤ s.card * m + base m k := by
  let e := s.orderEmbOfFin rfl
  have hen (i) : e i ∈ range n := hs (s.orderEmbOfFin_mem rfl i)
  have hr := rank_bounds e (fun i => mem_range.mp (hen i))
  let atRank (i : Fin k) : Fin s.card := ⟨s.card - 1 - i.val, by have := i.isLt; omega⟩
  let f (i : Fin k) := e (atRank i)
  have hf : Function.Injective f := by
    intro i j hij
    have h := congrArg Fin.val (e.injective hij : atRank i = atRank j)
    change s.card - 1 - i.val = s.card - 1 - j.val at h
    apply Fin.ext; have := i.isLt; have := j.isLt; omega
  have h := hg (univ.image f) (by
    intro i hi; obtain ⟨j, _, rfl⟩ := mem_image.mp hi; exact s.orderEmbOfFin_mem rfl _)
  rw [sum_image hf.injOn, card_image_of_injective _ hf, card_fin] at h
  rw [← Fin.sum_univ_eq_sum_range]
  refine (sum_le_sum fun i _ => ha ?_ (hen _) (hr (atRank i)).1).trans h
  exact mem_range.mpr ((hr (atRank i)).1.trans_lt (mem_range.mp (hen _)))

private lemma subset_le_suffix {n t : ℕ} {u : Finset ℕ} (ht : t ≤ n) (hu : u ⊆ range t)
    {a : ℕ → ℝ} (ha : MonotoneOn a (range n : Set ℕ)) :
    ∑ i ∈ u, a i ≤ ∑ j ∈ range u.card, a (t - 1 - j) := by
  let e := u.orderEmbOfFin rfl
  have he (i) : e i ∈ range t := hu (u.orderEmbOfFin_mem rfl i)
  have hrs := rank_bounds e (fun i => mem_range.mp (he i))
  have hcard : u.card ≤ t := (card_le_card hu).trans_eq (card_range t)
  calc
    _ = ∑ i : Fin u.card, a (e i) := by
      rw [← sum_image e.injective.injOn, image_orderEmbOfFin_univ]
    _ = ∑ i : Fin u.card, a (e i.rev) := (Equiv.sum_comp Fin.revPerm (fun i => a (e i))).symm
    _ ≤ ∑ i : Fin u.card, a (t - 1 - i.val) := by
      refine sum_le_sum fun i _ => ha (range_subset_range.mpr ht (he i.rev)) (mem_range.mpr ?_) ?_
      · have := i.isLt; omega
      · have h := (hrs i.rev).2; rw [Fin.val_rev] at h; have := i.isLt; omega
    _ = _ := Fin.sum_univ_eq_sum_range (fun j => a (t - 1 - j)) u.card

/-- **The harmonic prefix test decides continuous Box.** Index the $n$ boxes from zero and
order the capacities $a_0\le\cdots\le a_{n-1}$. With Maker moving first and $m>0$, Maker can
force a win exactly when some prefix of length $1\le t\le n$ satisfies
$\sum_{j=0}^{t-1}\max(a_{t-1-j}-mH_j,0)\le tm$, where $H_0=0$. Values of $a$ outside the
first $n$ indices are irrelevant.

Source: Dan Hefetz, Michael Krivelevich, Miloš Stojaković and Tibor Szabó, [*Continuous Box game*](https://www.tau.ac.il/~krivelev/BoxGame.pdf), manuscript of February 16, 2011, §1, Theorem 1.2 with the ordering convention of §1.1 (positive capacities). The subset-budget proof and extension allowing already nonpositive deficits are proved here. -/
theorem maker_wins_iff_harmonic_prefix {m : ℝ} (hm : 0 < m) (n : ℕ) (a : ℕ → ℝ)
    (ha : MonotoneOn a (range n : Set ℕ)) : Wins m (range n) a ↔
    ∃ t, 1 ≤ t ∧ t ≤ n ∧ (∑ j ∈ range t, max (a (t - 1 - j) - m * (harmonic j : ℝ)) 0) ≤ t * m := by
  have hdec (t : ℕ) (ht : t ≤ n) :
      AntitoneOn (fun j => a (t - 1 - j) - cap m j) (range t : Set ℕ) := by
    intro i hi j hj hij
    have hi' := mem_range.mp hi; have hj' := mem_range.mp hj
    exact sub_le_sub (ha (mem_range.mpr (by omega)) (mem_range.mpr (by omega)) (by omega))
      (cap_mono hm.le hij)
  constructor
  · intro h
    obtain ⟨s, hs, hne, hg⟩ := necessary hm _ _ h
    have ht := (card_le_card hs).trans_eq (card_range n)
    refine ⟨s.card, hne.card_pos, ht, (pos_sum_iff _ _ _ (hdec _ ht)).mpr ?_⟩
    intro k hk
    rw [sum_sub_distrib]
    linarith only [prefix_bound hs ha hg k hk]
  · rintro ⟨t, hpos, ht, h⟩
    have hpre := (pos_sum_iff _ _ _ (hdec _ ht)).mp h
    apply sufficient hm _ _ (range t) (range_subset_range.mpr ht)
      (nonempty_range_iff.mpr (by omega))
    intro u hu
    have hk := (card_le_card hu).trans_eq (card_range t)
    have hh := hpre u.card hk
    rw [sum_sub_distrib] at hh
    have hb := subset_le_suffix ht hu ha
    rw [card_range]; linarith only [hh, hb]

end MathlibExt.GameTheory.ContinuousBox
