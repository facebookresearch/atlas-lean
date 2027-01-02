/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Deletion

/-!
# Moments of the leaf law

For a set `A` of leaf labels, the moment `E[∏_{i ∈ A} σ_i]` of the Cavender–Farris–Neyman
leaf law of an unrooted tree is `0` when `|A|` is odd and `exp(-∑ w_e)` otherwise, the sum over
the edges whose recorded side meets `A` in an odd number of labels. Since a law on
`X → Bool` is determined by these moments, two trees on the same labels whose edges give the
same sums have the same leaf law.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

/- The character `∏_{i ∈ A} σ_i` of a state assignment. -/
def chi (A : Finset X) (σ : X → Bool) : ℝ := ∏ i ∈ A, spin (σ i)

/- The total length of the recorded sides meeting `A` in an odd number of labels. -/
def oddW (E : List (Finset X × ℝ)) (A : Finset X) : ℝ :=
  (E.map fun e => if Odd (A ∩ e.1).card then e.2 else 0).sum

theorem oddW_cons (e : Finset X × ℝ) (E : List (Finset X × ℝ)) (A : Finset X) :
    oddW (e :: E) A = (if Odd (A ∩ e.1).card then e.2 else 0) + oddW E A := by
  simp [oddW]

theorem oddW_append (E E' : List (Finset X × ℝ)) (A : Finset X) :
    oddW (E ++ E') A = oddW E A + oddW E' A := by
  simp [oddW]

theorem spin_pow (b : Bool) (m : ℕ) : spin b ^ m = if Even m then 1 else spin b := by
  cases b
  · simp only [spin, Bool.false_eq_true, ite_false]
    split_ifs with h
    · exact h.neg_one_pow
    · exact (Nat.not_even_iff_odd.mp h).neg_one_pow
  · simp [spin]

section Sums

variable {α : Type*} [Fintype α]

theorem sum_toReal_mul_const' (p : PMF α) (c : ℝ) : ∑ a, (p a).toReal * c = c := by
  rw [← Finset.sum_mul, sum_toReal_pmf, one_mul]

theorem sum_toReal_mul_left' (p : PMF α) (A : ℝ) (g : α → ℝ) :
    ∑ a, (p a).toReal * (A * g a) = A * ∑ a, (p a).toReal * g a := by
  rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => by ring

theorem sum_toReal_mul_right' (p : PMF α) (g : α → ℝ) (B : ℝ) :
    ∑ a, (p a).toReal * (g a * B) = (∑ a, (p a).toReal * g a) * B := by
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun _ _ => by ring

end Sums

/- Under an edge of nonnegative weight `w`, the expected `m`-th power of the child's spin is the
`m`-th power of the parent's spin, times `e^{-w}` when `m` is odd. -/
theorem pmfExp_edgeStep_spin_pow {w : ℝ} (hw : 0 ≤ w) (c : Bool) (m : ℕ) :
    pmfExp (edgeStep w c) (fun b => spin b ^ m) =
      spin c ^ m * (if Odd m then Real.exp (-w) else 1) := by
  simp only [spin_pow]
  by_cases hm : Even m
  · simp only [hm, ite_true, Nat.not_odd_iff_even.mpr hm, ite_false, mul_one]
    exact pmfExp_const _ _
  · have hm' : Odd m := Nat.not_even_iff_odd.mp hm
    simp only [hm, ite_false, hm', ite_true]
    exact pmfExp_edgeStep_spin hw c

theorem chi_combine {L : List X} (A Al Ar : Finset X) (hAl : ∀ i ∈ Al, i ∈ L)
    (hAr : ∀ i ∈ Ar, i ∉ L) (hA : A = Al ∪ Ar) (hdisj : Disjoint Al Ar) (fl fr : X → Bool) :
    chi A (fun x => if x ∈ L then fl x else fr x) = chi Al fl * chi Ar fr := by
  unfold chi
  rw [hA, Finset.prod_union hdisj]
  congr 1
  · exact Finset.prod_congr rfl fun i hi => by simp [hAl i hi]
  · exact Finset.prod_congr rfl fun i hi => by simp [hAr i hi]

theorem sides_subset_leafset {t : RTree X} (hnd : (rlabels t).Nodup) :
    ∀ e ∈ rtreeEdges t, e.1 ⊆ rtreeLeafset t := by
  induction t with
  | leaf _ => simp [rtreeEdges]
  | node a l b r ihl ihr =>
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd
    intro e he
    simp only [rtreeEdges, List.mem_cons, List.mem_append] at he
    rw [rtreeLeafset_node]
    rcases he with rfl | rfl | he | he
    · exact Finset.subset_union_left
    · exact Finset.subset_union_right
    · exact (ihl hnd.1 e he).trans Finset.subset_union_left
    · exact (ihr hnd.2.1 e he).trans Finset.subset_union_right

theorem oddW_inter {E : List (Finset X × ℝ)} {S A : Finset X} (hE : ∀ e ∈ E, e.1 ⊆ S) :
    oddW E A = oddW E (A ∩ S) := by
  unfold oddW
  congr 1
  refine List.map_congr_left fun e he => ?_
  rw [Finset.inter_assoc, Finset.inter_eq_right.mpr (hE e he)]

/- **Moments of the rooted leaf law.** For a rooted tree with nonnegative branch lengths and
distinct labels, root state `c`, and a set `A` of its labels,
`E[∏_{i ∈ A} σ_i] = spin(c)^{|A|} exp(-∑ w_e)` over the edges whose side meets `A` oddly. -/
theorem pmfExp_rtreeLeafLaw_chi [Fintype X] (t : RTree X)
    (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) (hnd : (rlabels t).Nodup) (A : Finset X)
    (hA : A ⊆ rtreeLeafset t) (c : Bool) :
    pmfExp (rtreeLeafLaw t c) (chi A) = spin c ^ A.card * Real.exp (-oddW (rtreeEdges t) A) := by
  induction t generalizing A c with
  | leaf y =>
    simp only [rtreeLeafLaw, pmfExp_pure, chi, Finset.prod_const, rtreeEdges, oddW, List.map_nil,
      List.sum_nil, neg_zero, Real.exp_zero, mul_one]
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    have ha : 0 ≤ a := ht a (Or.inl rfl)
    have hb : 0 ≤ b := ht b (Or.inr (Or.inl rfl))
    have htl : ∀ w ∈ rtreeEdgeLengths l, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))
    have htr : ∀ w ∈ rtreeEdgeLengths r, 0 ≤ w := fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))
    have hnd' := hnd
    rw [rlabels, leaves_node_map_fst, List.nodup_append] at hnd'
    obtain ⟨hndl, hndr, hdisj⟩ := hnd'
    set Al := A ∩ rtreeLeafset l
    set Ar := A ∩ rtreeLeafset r
    have hLR : Disjoint (rtreeLeafset l) (rtreeLeafset r) := by
      rw [Finset.disjoint_left]
      intro x hl hr
      exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
    have hAeq : A = Al ∪ Ar := by
      rw [← Finset.inter_union_distrib_left, ← rtreeLeafset_node a l b r,
        Finset.inter_eq_left.mpr hA]
    have hAd : Disjoint Al Ar :=
      Finset.disjoint_of_subset_left Finset.inter_subset_right
        (Finset.disjoint_of_subset_right Finset.inter_subset_right hLR)
    have hcard : A.card = Al.card + Ar.card := by rw [hAeq, Finset.card_union_of_disjoint hAd]
    have hcomb : ∀ fl fr : X → Bool,
        chi A (fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x) =
          chi Al fl * chi Ar fr := fun fl fr =>
      chi_combine A Al Ar (fun i hi => mem_rtreeLeafset.mp (Finset.mem_inter.mp hi).2)
        (fun i hi h => Finset.disjoint_left.mp hLR (mem_rtreeLeafset.mpr h)
          (Finset.mem_inter.mp hi).2) hAeq hAd fl fr
    have hl := ihl htl hndl Al Finset.inter_subset_right
    have hr := ihr htr hndr Ar Finset.inter_subset_right
    simp only [pmfExp] at hl hr
    simp only [rtreeLeafLaw, pmfExp_bind, pmfExp_pure, hcomb]
    simp only [sum_toReal_mul_right', sum_toReal_mul_left', hl, hr]
    have hel := pmfExp_edgeStep_spin_pow ha c Al.card
    have her := pmfExp_edgeStep_spin_pow hb c Ar.card
    simp only [pmfExp] at hel her
    rw [hel, her]
    -- the exponent
    have hW : oddW (rtreeEdges (.node a l b r)) A = (if Odd Al.card then a else 0) +
        ((if Odd Ar.card then b else 0) + (oddW (rtreeEdges l) Al + oddW (rtreeEdges r) Ar)) := by
      simp only [rtreeEdges, oddW_cons, oddW_append]
      rw [oddW_inter (sides_subset_leafset hndl), oddW_inter (sides_subset_leafset hndr)]
    rw [hW, hcard, pow_add]
    simp only [neg_add, Real.exp_add]
    split_ifs <;> (try simp only [neg_zero, Real.exp_zero]) <;> ring

theorem boolPMF_half_toReal (b : Bool) : (boolPMF (1 / 2) b).toReal = 1 / 2 := by
  have h : min (max (1 / 2 : ℝ) 0) 1 = 1 / 2 := by norm_num
  cases b <;> simp only [boolPMF, PMF.ofFintype_apply, Bool.false_eq_true, ite_false, ite_true,
    h] <;> norm_num

theorem sum_boolPMF_half_spin_pow (m : ℕ) :
    ∑ b, (boolPMF (1 / 2) b).toReal * spin b ^ m = if Even m then 1 else 0 := by
  simp only [Fintype.sum_bool, boolPMF_half_toReal, spin_pow]
  split_ifs <;> norm_num [spin]

/- **Moments of the leaf law.** For an unrooted tree with nonnegative branch lengths and
distinct labels, and a set `A` of its labels, `E[∏_{i ∈ A} σ_i]` is `0` when `|A|` is odd and
`exp(-∑ w_e)` otherwise, the sum over the edges whose recorded side meets `A` oddly. -/
theorem pmfExp_leafLaw_chi [Fintype X] (T : UTree X)
    (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hnd : T.labels.Nodup) (A : Finset X)
    (hA : A ⊆ labelSet T) :
    pmfExp (leafLaw T) (chi A) =
      if Even A.card then Real.exp (-oddW (utreeEdges T) A) else 0 := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hT
  have h0 : 0 ≤ T.len := hT _ (Or.inl rfl)
  have htl : ∀ w ∈ rtreeEdgeLengths T.left, 0 ≤ w := fun w hw => hT w (Or.inr (Or.inl hw))
  have htr : ∀ w ∈ rtreeEdgeLengths T.right, 0 ≤ w := fun w hw => hT w (Or.inr (Or.inr hw))
  have hnd' := hnd
  rw [labels_eq, List.nodup_append] at hnd'
  obtain ⟨hndl, hndr, hdisj⟩ := hnd'
  set Al := A ∩ rtreeLeafset T.left
  set Ar := A ∩ rtreeLeafset T.right
  have hLR : Disjoint (rtreeLeafset T.left) (rtreeLeafset T.right) := by
    rw [Finset.disjoint_left]
    intro x hl hr
    exact hdisj _ (mem_rtreeLeafset.mp hl) _ (mem_rtreeLeafset.mp hr) rfl
  have hAeq : A = Al ∪ Ar := by
    rw [← Finset.inter_union_distrib_left, ← labelSet_eq_union, Finset.inter_eq_left.mpr hA]
  have hAd : Disjoint Al Ar :=
    Finset.disjoint_of_subset_left Finset.inter_subset_right
      (Finset.disjoint_of_subset_right Finset.inter_subset_right hLR)
  have hcard : A.card = Al.card + Ar.card := by rw [hAeq, Finset.card_union_of_disjoint hAd]
  have hcomb : ∀ fl fr : X → Bool,
      chi A (fun x => if x ∈ T.left.leaves.map Prod.fst then fl x else fr x) =
        chi Al fl * chi Ar fr := fun fl fr =>
    chi_combine A Al Ar (fun i hi => mem_rtreeLeafset.mp (Finset.mem_inter.mp hi).2)
      (fun i hi h => Finset.disjoint_left.mp hLR (mem_rtreeLeafset.mpr h)
        (Finset.mem_inter.mp hi).2) hAeq hAd fl fr
  have hl := fun c => pmfExp_rtreeLeafLaw_chi T.left htl hndl Al Finset.inter_subset_right c
  have hr := fun c => pmfExp_rtreeLeafLaw_chi T.right htr hndr Ar Finset.inter_subset_right c
  simp only [pmfExp] at hl hr
  simp only [leafLaw, pmfExp_bind, pmfExp_pure, hcomb]
  simp only [sum_toReal_mul_right', sum_toReal_mul_left', hl, hr]
  have her := fun c => pmfExp_edgeStep_spin_pow h0 c Ar.card
  simp only [pmfExp] at her
  simp only [her]
  have hW : oddW (utreeEdges T) A = (if Odd Al.card then T.len else 0) +
      (oddW (rtreeEdges T.left) Al + oddW (rtreeEdges T.right) Ar) := by
    simp only [utreeEdges, oddW_cons, oddW_append]
    rw [oddW_inter (sides_subset_leafset hndl), oddW_inter (sides_subset_leafset hndr)]
  set c : ℝ := if Odd Ar.card then Real.exp (-T.len) else 1
  have hsum : ∀ x : Bool, spin x ^ Al.card * Real.exp (-oddW (rtreeEdges T.left) Al) *
      ((spin x ^ Ar.card * c) * Real.exp (-oddW (rtreeEdges T.right) Ar)) =
      spin x ^ A.card * (Real.exp (-oddW (rtreeEdges T.left) Al) * c *
        Real.exp (-oddW (rtreeEdges T.right) Ar)) := by
    intro x; rw [hcard, pow_add]; ring
  simp only [hsum, sum_toReal_mul_right', sum_boolPMF_half_spin_pow]
  by_cases hev : Even A.card
  · simp only [hev, ite_true, one_mul]
    have hpar : Odd Ar.card ↔ Odd Al.card := by
      rw [hcard] at hev
      constructor <;> intro h
      · by_contra h'
        rw [Nat.not_odd_iff_even] at h'
        exact Nat.not_even_iff_odd.mpr (h'.add_odd h) hev
      · by_contra h'
        rw [Nat.not_odd_iff_even] at h'
        exact Nat.not_even_iff_odd.mpr (h.add_even h') hev
    rw [hW]
    simp only [c, hpar]
    split_ifs <;> simp only [neg_add, Real.exp_add, neg_zero, Real.exp_zero] <;> ring
  · simp only [hev, ite_false, zero_mul]

/-! ### A law on `X → Bool` is determined by its moments -/

theorem one_add_spin_mul (a b : Bool) : 1 + spin a * spin b = if b = a then 2 else 0 := by
  cases a <;> cases b <;> norm_num [spin]

omit [DecidableEq X] in
theorem sum_chi_mul_chi [Fintype X] (σ₀ σ : X → Bool) :
    ∑ A ∈ (Finset.univ : Finset X).powerset, chi A σ₀ * chi A σ =
      if σ = σ₀ then 2 ^ Fintype.card X else 0 := by
  have h : ∀ A : Finset X, chi A σ₀ * chi A σ = ∏ i ∈ A, (spin (σ₀ i) * spin (σ i)) := by
    intro A; simp only [chi, ← Finset.prod_mul_distrib]
  simp only [h, ← Finset.prod_one_add, one_add_spin_mul]
  by_cases hσ : σ = σ₀
  · subst hσ; simp [Finset.card_univ]
  · simp only [hσ, ite_false]
    obtain ⟨i, hi⟩ : ∃ i, σ i ≠ σ₀ i := by
      by_contra h'; push Not at h'; exact hσ (funext h')
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/- **Fourier inversion.** Two laws on `X → Bool` with the same moments `E[∏_{i ∈ A} σ_i]` for
every `A` are equal. -/
theorem pmf_ext_of_chi [Fintype X] {p q : PMF (X → Bool)}
    (h : ∀ A : Finset X, pmfExp p (chi A) = pmfExp q (chi A)) : p = q := by
  have key : ∀ (r : PMF (X → Bool)) (σ₀ : X → Bool),
      ∑ A ∈ (Finset.univ : Finset X).powerset, chi A σ₀ * pmfExp r (chi A) =
        (r σ₀).toReal * 2 ^ Fintype.card X := by
    intro r σ₀
    simp only [pmfExp, Finset.mul_sum]
    rw [Finset.sum_comm]
    have : ∀ σ : X → Bool, ∑ A ∈ (Finset.univ : Finset X).powerset,
        chi A σ₀ * ((r σ).toReal * chi A σ) =
          (r σ).toReal * (if σ = σ₀ then 2 ^ Fintype.card X else 0) := by
      intro σ
      rw [← sum_chi_mul_chi σ₀ σ, Finset.mul_sum]
      exact Finset.sum_congr rfl fun A _ => by ring
    simp only [this, mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ext σ₀
  have h1 := key p σ₀
  have h2 := key q σ₀
  simp only [h] at h1
  rw [h1] at h2
  have h3 : (p σ₀).toReal = (q σ₀).toReal := by
    have hpos : (0 : ℝ) < 2 ^ Fintype.card X := by positivity
    exact mul_right_cancel₀ hpos.ne' h2
  exact (ENNReal.toReal_eq_toReal_iff' (p.apply_ne_top _) (q.apply_ne_top _)).mp h3

/- **Equal odd-side sums give equal leaf laws.** Two unrooted trees with nonnegative branch
lengths, distinct labels and all of `X` as labels have the same leaf law when, for every
even-size `A`, the total length of the sides meeting `A` oddly is the same. -/
theorem leafLaw_eq_of_oddW [Finite X] {T T' : UTree X}
    (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (hT' : ∀ w ∈ utreeEdgeLengths T', 0 ≤ w)
    (hnd : T.labels.Nodup) (hnd' : T'.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels)
    (hL' : ∀ x : X, x ∈ T'.labels)
    (hW : ∀ A : Finset X, Even A.card → oddW (utreeEdges T) A = oddW (utreeEdges T') A) :
    leafLaw T = leafLaw T' := by
  have := Fintype.ofFinite X
  refine pmf_ext_of_chi fun A => ?_
  rw [pmfExp_leafLaw_chi T hT hnd A (fun x _ => mem_labelSet.mpr (hL x)),
    pmfExp_leafLaw_chi T' hT' hnd' A (fun x _ => mem_labelSet.mpr (hL' x))]
  split_ifs with hA
  · rw [hW A hA]
  · rfl

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
