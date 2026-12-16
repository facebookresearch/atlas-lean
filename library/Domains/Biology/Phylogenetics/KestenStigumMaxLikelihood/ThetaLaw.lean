/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.MatchingLaw

/-!
# The two-state model with an arbitrary correlation on each edge

Along an edge with correlation `θ ∈ [0, 1]` the child state equals the parent state with
probability `(1 + θ)/2`; the CFN edge of length `w` has `θ = e^{-w}`, an open edge of the
random-cluster representation has `θ = 1` and a closed one `θ = 0`. With correlations indexed by
edge addresses, the leaf law has moments `E[∏_{i ∈ A} σ_i] = [|A| even] ∏ θ_e` over the edges
meeting `A` oddly.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X]

-- The child state across an edge of correlation `θ`.
noncomputable def edgeStepθ (θ : ℝ) (c : Bool) : PMF Bool :=
  (boolPMF ((1 - θ) / 2)).bind fun flip => PMF.pure (c.xor flip)

-- The leaf law of a rooted subtree at address `pre`, edge correlations given by address.
noncomputable def rlawθ (θ : List Bool → ℝ) (pre : List Bool) : RTree X → Bool → PMF (X → Bool)
  | .leaf _, c => PMF.pure fun _ => c
  | .node _ l _ r, c =>
    (edgeStepθ (θ (pre ++ [false])) c).bind fun bl =>
    (edgeStepθ (θ (pre ++ [true])) c).bind fun br =>
    (rlawθ θ (pre ++ [false]) l bl).bind fun fl =>
    (rlawθ θ (pre ++ [true]) r br).bind fun fr =>
    PMF.pure fun x => if x ∈ l.leaves.map Prod.fst then fl x else fr x

/- The leaf law of an unrooted tree with edge correlations `θ` given by edge address (uniform
state at the left root `[false]`). -/
noncomputable def ulawθ (T : UTree X) (θ : List Bool → ℝ) : PMF (X → Bool) :=
  (boolPMF (1 / 2)).bind fun bl =>
  (edgeStepθ (θ [true]) bl).bind fun br =>
  (rlawθ θ [false] T.left bl).bind fun fl =>
  (rlawθ θ [true] T.right br).bind fun fr =>
  PMF.pure fun x => if x ∈ T.left.leaves.map Prod.fst then fl x else fr x

theorem edgeStepθ_apply {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (b c : Bool) :
    edgeStepθ θ b c = ENNReal.ofReal (if c = b then (1 + θ) / 2 else (1 - θ) / 2) := by
  have hp0 : 0 ≤ (1 - θ) / 2 := by linarith
  have hp1 : (1 - θ) / 2 ≤ 1 := by linarith
  rw [edgeStepθ, PMF.bind_apply, tsum_fintype, Fintype.sum_bool, PMF.pure_apply, PMF.pure_apply,
    boolPMF_apply hp0 hp1, boolPMF_apply hp0 hp1]
  cases b <;> cases c <;> simp <;> ring_nf

theorem pmfExp_edgeStepθ_spin_pow {θ : ℝ} (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (c : Bool) (m : ℕ) :
    pmfExp (edgeStepθ θ c) (fun b => spin b ^ m) = spin c ^ m * (if Odd m then θ else 1) := by
  simp only [pmfExp, Fintype.sum_bool, edgeStepθ_apply h0 h1, spin_pow]
  have ha : 0 ≤ (1 + θ) / 2 := by linarith
  have hb : 0 ≤ (1 - θ) / 2 := by linarith
  by_cases hm : Even m
  · have ho : ¬Odd m := Nat.not_odd_iff_even.mpr hm
    cases c <;> simp [hm, ho, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb] <;> ring
  · have ho : Odd m := Nat.not_even_iff_odd.mp hm
    cases c <;> simp [hm, ho, ENNReal.toReal_ofReal ha, ENNReal.toReal_ofReal hb, spin] <;> ring

-- The product of the correlations of the edges of a rooted subtree at `pre` meeting `A` oddly.
noncomputable def oddP (θ : List Bool → ℝ) (pre : List Bool) (t : RTree X) (A : Finset X) : ℝ :=
  ((raddrs t).map fun p => if Odd (A ∩ rbelow t p).card then θ (pre ++ p) else 1).prod

theorem oddP_node (θ : List Bool → ℝ) (pre : List Bool) (a : ℝ) (l : RTree X) (b : ℝ)
    (r : RTree X) (A : Finset X) :
    oddP θ pre (.node a l b r) A =
      (if Odd (A ∩ rtreeLeafset l).card then θ (pre ++ [false]) else 1) *
      ((if Odd (A ∩ rtreeLeafset r).card then θ (pre ++ [true]) else 1) *
        (oddP θ (pre ++ [false]) l (A ∩ rtreeLeafset l) *
          oddP θ (pre ++ [true]) r (A ∩ rtreeLeafset r))) := by
  unfold oddP
  simp only [raddrs, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_map]
  have e1 : rbelow (.node a l b r) [false] = rtreeLeafset l := by
    rw [rbelow_node_false, rbelow_nil]
  have e2 : rbelow (.node a l b r) [true] = rtreeLeafset r := by
    rw [rbelow_node_true, rbelow_nil]
  rw [e1, e2]
  congr 3
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, rbelow_node_false, List.append_assoc, List.cons_append,
      List.nil_append, Finset.inter_assoc,
      Finset.inter_eq_right.mpr (rbelow_subset l p)]
    congr 1
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, rbelow_node_true, List.append_assoc, List.cons_append,
      List.nil_append, Finset.inter_assoc,
      Finset.inter_eq_right.mpr (rbelow_subset r p)]
    congr 1

/- **Moments of the leaf law with edge correlations**, for a rooted subtree at address `pre`
with distinct labels and correlations in `[0, 1]`: `E[∏_{i ∈ A} σ_i] = spin(c)^{|A|} ∏ θ_e` over
the edges meeting `A` oddly. -/
theorem pmfExp_rlawθ_chi [Fintype X] (θ : List Bool → ℝ) (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1)
    (pre : List Bool) (t : RTree X) (hnd : (rlabels t).Nodup) (A : Finset X)
    (hA : A ⊆ rtreeLeafset t) (c : Bool) :
    pmfExp (rlawθ θ pre t c) (chi A) = spin c ^ A.card * oddP θ pre t A := by
  induction t generalizing pre A c with
  | leaf y =>
    simp only [rlawθ, pmfExp_pure, chi, Finset.prod_const, oddP, raddrs, List.map_nil,
      List.prod_nil, mul_one]
  | node a l b r ihl ihr =>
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
    have hl := fun c => ihl (pre ++ [false]) hndl Al Finset.inter_subset_right c
    have hr := fun c => ihr (pre ++ [true]) hndr Ar Finset.inter_subset_right c
    simp only [pmfExp] at hl hr
    simp only [rlawθ, pmfExp_bind, pmfExp_pure, hcomb]
    simp only [sum_toReal_mul_right', sum_toReal_mul_left', hl, hr]
    have hel := pmfExp_edgeStepθ_spin_pow (hθ (pre ++ [false])).1 (hθ (pre ++ [false])).2 c
      Al.card
    have her := pmfExp_edgeStepθ_spin_pow (hθ (pre ++ [true])).1 (hθ (pre ++ [true])).2 c
      Ar.card
    simp only [pmfExp] at hel her
    rw [hel, her, oddP_node, hcard, pow_add]
    ring

-- The product of the correlations of the edges of an unrooted tree meeting `A` oddly.
noncomputable def oddPU (θ : List Bool → ℝ) (T : UTree X) (A : Finset X) : ℝ :=
  ((uaddrs T).map fun e => if Odd (A ∩ ubelow T e).card then θ e else 1).prod

theorem oddPU_eq (θ : List Bool → ℝ) (T : UTree X) (A : Finset X) :
    oddPU θ T A = (if Odd (A ∩ rtreeLeafset T.right).card then θ [true] else 1) *
      (oddP θ [false] T.left (A ∩ rtreeLeafset T.left) *
        oddP θ [true] T.right (A ∩ rtreeLeafset T.right)) := by
  unfold oddPU oddP
  simp only [uaddrs, List.map_cons, List.prod_cons, List.map_append, List.prod_append,
    List.map_map]
  have e0 : ubelow T [true] = rtreeLeafset T.right := by
    rw [show ubelow T [true] = rbelow T.right [] from rfl, rbelow_nil]
  rw [e0]
  congr 2
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, ubelow, List.cons_append, List.nil_append, Finset.inter_assoc,
      Finset.inter_eq_right.mpr (rbelow_subset T.left p)]
    congr 1
  · congr 1
    refine List.map_congr_left fun p _ => ?_
    simp only [Function.comp_apply, ubelow, List.cons_append, List.nil_append, Finset.inter_assoc,
      Finset.inter_eq_right.mpr (rbelow_subset T.right p)]
    congr 1

/- **Moments of the leaf law with edge correlations** of an unrooted tree with distinct labels
and correlations in `[0, 1]`: for a set `A` of labels, `E[∏_{i ∈ A} σ_i]` is `0` for odd `|A|`
and otherwise the product of the correlations of the edges meeting `A` oddly. -/
theorem pmfExp_ulawθ_chi [Fintype X] (T : UTree X) (θ : List Bool → ℝ)
    (hθ : ∀ e, 0 ≤ θ e ∧ θ e ≤ 1) (hnd : T.labels.Nodup) (A : Finset X)
    (hA : A ⊆ labelSet T) :
    pmfExp (ulawθ T θ) (chi A) = if Even A.card then oddPU θ T A else 0 := by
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
  have hl := fun c => pmfExp_rlawθ_chi θ hθ [false] T.left hndl Al Finset.inter_subset_right c
  have hr := fun c => pmfExp_rlawθ_chi θ hθ [true] T.right hndr Ar Finset.inter_subset_right c
  simp only [pmfExp] at hl hr
  simp only [ulawθ, pmfExp_bind, pmfExp_pure, hcomb]
  simp only [sum_toReal_mul_right', sum_toReal_mul_left', hl, hr]
  have her := fun c => pmfExp_edgeStepθ_spin_pow (hθ [true]).1 (hθ [true]).2 c Ar.card
  simp only [pmfExp] at her
  simp only [her]
  set c : ℝ := if Odd Ar.card then θ [true] else 1
  have hsum : ∀ x : Bool, spin x ^ Al.card * oddP θ [false] T.left Al *
      ((spin x ^ Ar.card * c) * oddP θ [true] T.right Ar) =
      spin x ^ A.card * (c * (oddP θ [false] T.left Al * oddP θ [true] T.right Ar)) := by
    intro x; rw [hcard, pow_add]; ring
  simp only [hsum, sum_toReal_mul_right', sum_boolPMF_half_spin_pow, oddPU_eq, c]
  split_ifs <;> ring

omit [DecidableEq X] in
theorem redgeLen_nonneg {t : RTree X} (ht : ∀ w ∈ rtreeEdgeLengths t, 0 ≤ w) (p : List Bool) :
    0 ≤ redgeLen t p := by
  induction t generalizing p with
  | leaf _ => cases p <;> simp [redgeLen]
  | node a l b r ihl ihr =>
    simp only [rtreeEdgeLengths, List.mem_cons, List.mem_append] at ht
    rcases p with _ | ⟨c, q⟩
    · simp [redgeLen]
    · rcases q with _ | ⟨d, q'⟩
      · cases c
        · exact ht a (Or.inl rfl)
        · exact ht b (Or.inr (Or.inl rfl))
      · cases c
        · exact ihl (fun w hw => ht w (Or.inr (Or.inr (Or.inl hw)))) _
        · exact ihr (fun w hw => ht w (Or.inr (Or.inr (Or.inr hw)))) _

omit [DecidableEq X] in
theorem uw_nonneg {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (e : List Bool) :
    0 ≤ uw T e := by
  simp only [utreeEdgeLengths, List.mem_cons, List.mem_append] at hT
  rcases e with _ | ⟨c, q⟩
  · simp [uw]
  · cases c
    · exact redgeLen_nonneg (fun w hw => hT w (Or.inr (Or.inl hw))) q
    · rcases q with _ | ⟨d, q'⟩
      · exact hT _ (Or.inl rfl)
      · exact redgeLen_nonneg (fun w hw => hT w (Or.inr (Or.inr hw))) _

-- The CFN edge correlations of an unrooted tree.
noncomputable def θ₀ (T : UTree X) (e : List Bool) : ℝ := Real.exp (-uw T e)

omit [DecidableEq X] in
theorem θ₀_mem {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (e : List Bool) :
    0 ≤ θ₀ T e ∧ θ₀ T e ≤ 1 :=
  ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (by linarith [uw_nonneg hT e])⟩

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- **The CFN leaf law is the leaf law with edge correlations `e^{-w}`.** -/
theorem leafLaw_eq_ulawθ [Fintype X] {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) : leafLaw T = ulawθ T (θ₀ T) := by
  refine pmf_ext_of_chi fun A => ?_
  have hA : A ⊆ labelSet T := fun x _ => List.mem_toFinset.mpr (hL x)
  rw [pmfExp_leafLaw_chi T hT hnd A hA, pmfExp_ulawθ_chi T _ (θ₀_mem hT) hnd A hA]
  split_ifs with hev
  · rw [oddW_utreeEdges_eq hnd hA hev, oddPU]
    have key : ∀ L : List (List Bool),
        Real.exp (-(L.map fun e => if Odd (A ∩ ubelow T e).card then uw T e else 0).sum) =
          (L.map fun e => if Odd (A ∩ ubelow T e).card then θ₀ T e else 1).prod := by
      intro L
      induction L with
      | nil => simp
      | cons e L ih =>
        simp only [List.map_cons, List.sum_cons, List.prod_cons, neg_add, Real.exp_add, ih]
        congr 1
        split_ifs <;> simp [θ₀]
    exact key _
  · rfl

/-! ### The random-cluster representation on a set of edges -/

-- Independent open/closed states on the edges of `H`, open with probability `p e`.
noncomputable def bernH (H : Finset (List Bool)) (p : List Bool → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) : PMF (H → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (∏ e : H, if ω e then p e else 1 - p e)) (by
    have hnn : ∀ (e : H) (b : Bool), 0 ≤ (if b then p e else 1 - p e) := fun e b => by
      cases b <;> simp [(hp e).1, (hp e).2]
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => Finset.prod_nonneg fun e _ => hnn e (ω e)]
    rw [(Fintype.prod_sum (fun (e : H) (b : Bool) => if b then p e else 1 - p e)).symm]
    simp)

theorem bernH_toReal (H : Finset (List Bool)) (p : List Bool → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (ω : H → Bool) : (bernH H p hp ω).toReal = ∏ e : H, if ω e then p e else 1 - p e := by
  rw [bernH, PMF.ofFintype_apply, ENNReal.toReal_ofReal]
  exact Finset.prod_nonneg fun e _ => by cases ω e <;> simp [(hp e).1, (hp e).2]

-- The edge correlations given open/closed states on `H` (`1` open, `0` closed) and the CFN
-- correlations elsewhere.
noncomputable def θω (T : UTree X) (H : Finset (List Bool)) (ω : H → Bool) (e : List Bool) : ℝ :=
  if h : e ∈ H then (if ω ⟨e, h⟩ then 1 else 0) else θ₀ T e

omit [DecidableEq X] in
theorem θω_mem {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w) (H : Finset (List Bool))
    (ω : H → Bool) (e : List Bool) : 0 ≤ θω T H ω e ∧ θω T H ω e ≤ 1 := by
  unfold θω
  split_ifs
  · simp
  · simp
  · exact θ₀_mem hT e

theorem oddPU_eq_prod (θ : List Bool → ℝ) (T : UTree X) (A : Finset X) :
    oddPU θ T A = ∏ e ∈ (uaddrs T).toFinset, if Odd (A ∩ ubelow T e).card then θ e else 1 := by
  rw [oddPU, List.prod_toFinset _ (uaddrs_nodup T)]

-- Only the proof uses `Fintype X`.
set_option linter.unusedFintypeInType false in
/- **The random-cluster representation on a set of edges.** For a set `H` of edges of a
phylogeny, the CFN leaf law is the mixture, over independent open/closed states on `H` (open
with probability `e^{-w_e}`), of the leaf laws with open edges of correlation `1` and closed
edges of correlation `0`. -/
theorem leafLaw_eq_mix [Fintype X] {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    (hnd : T.labels.Nodup) (hL : ∀ x : X, x ∈ T.labels) {H : Finset (List Bool)}
    (hH : H ⊆ (uaddrs T).toFinset) :
    leafLaw T = (bernH H (θ₀ T) (θ₀_mem hT)).bind fun ω => ulawθ T (θω T H ω) := by
  refine pmf_ext_of_chi fun A => ?_
  have hA : A ⊆ labelSet T := fun x _ => List.mem_toFinset.mpr (hL x)
  rw [leafLaw_eq_ulawθ hT hnd hL, pmfExp_ulawθ_chi T _ (θ₀_mem hT) hnd A hA, pmfExp_bind]
  simp only [pmfExp_ulawθ_chi T _ (θω_mem hT H _) hnd A hA]
  split_ifs with hev
  · set U := (uaddrs T).toFinset
    set g : (List Bool → ℝ) → List Bool → ℝ :=
      fun θ e => if Odd (A ∩ ubelow T e).card then θ e else 1 with hg
    have hsplit : ∀ θ : List Bool → ℝ, oddPU θ T A = (∏ e ∈ U \ H, g θ e) * ∏ e ∈ H, g θ e :=
      fun θ => by rw [oddPU_eq_prod, Finset.prod_sdiff hH]
    simp only [hsplit]
    have hout : ∀ ω : H → Bool, ∏ e ∈ U \ H, g (θω T H ω) e = ∏ e ∈ U \ H, g (θ₀ T) e :=
      fun ω => Finset.prod_congr rfl fun e he => by
        simp only [hg, θω, (Finset.mem_sdiff.mp he).2, dite_false]
    simp only [hout]
    set C := ∏ e ∈ U \ H, g (θ₀ T) e
    have hin : ∀ ω : H → Bool, (bernH H (θ₀ T) (θ₀_mem hT) ω).toReal *
        (C * ∏ e ∈ H, g (θω T H ω) e) = C * ∏ e : H, ((if ω e then θ₀ T e else 1 - θ₀ T e) *
          (if Odd (A ∩ ubelow T e).card then (if ω e then (1 : ℝ) else 0) else 1)) := by
      intro ω
      rw [bernH_toReal, ← Finset.prod_coe_sort H, mul_left_comm, ← Finset.prod_mul_distrib]
      congr 2
      funext e
      simp only [hg, θω, e.2, dite_true]
    simp only [hin, ← Finset.mul_sum]
    rw [(Fintype.prod_sum (fun (e : H) (b : Bool) => (if b then θ₀ T e else 1 - θ₀ T e) *
      (if Odd (A ∩ ubelow T e).card then (if b then (1 : ℝ) else 0) else 1))).symm,
      ← Finset.prod_coe_sort H]
    congr 1
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false, hg]
    split_ifs <;> ring
  · simp

omit [DecidableEq X] in
/- **The probability that a set of edges is open** in the random-cluster states: the product
of their opening probabilities. -/
theorem sum_bernH_prod_θω {T : UTree X} (hT : ∀ w ∈ utreeEdgeLengths T, 0 ≤ w)
    {H E : Finset (List Bool)} (hE : E ⊆ H) :
    ∑ ω : H → Bool, (bernH H (θ₀ T) (θ₀_mem hT) ω).toReal * ∏ e ∈ E, θω T H ω e =
      ∏ e ∈ E, θ₀ T e := by
  have hsub : ∀ f : List Bool → ℝ, ∏ e ∈ E, f e = ∏ e ∈ H, if e ∈ E then f e else 1 := by
    intro f
    rw [Finset.prod_ite_mem, Finset.inter_eq_right.mpr hE]
  have hrw : ∀ ω : H → Bool, ∏ e ∈ E, θω T H ω e =
      ∏ e : H, (if (e : List Bool) ∈ E then (if ω e then (1 : ℝ) else 0) else 1) := by
    intro ω
    rw [hsub, ← Finset.prod_coe_sort H]
    refine Finset.prod_congr rfl fun e _ => ?_
    simp only [θω, e.2, dite_true]
  simp only [hrw, bernH_toReal, ← Finset.prod_mul_distrib]
  rw [(Fintype.prod_sum (fun (e : H) (b : Bool) => (if b then θ₀ T e else 1 - θ₀ T e) *
    (if (e : List Bool) ∈ E then (if b then (1 : ℝ) else 0) else 1))).symm, hsub,
    ← Finset.prod_coe_sort H]
  refine Finset.prod_congr rfl fun e _ => ?_
  simp only [Fintype.sum_bool, ite_true, Bool.false_eq_true, ite_false]
  split_ifs <;> ring

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
