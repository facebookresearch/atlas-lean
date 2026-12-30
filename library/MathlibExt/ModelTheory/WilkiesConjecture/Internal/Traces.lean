/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.ModelTheory.WilkiesConjecture.Internal.Expansion

/-!
# Finite traces of exponential families and real quantifiers
-/

@[expose] public section

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter Topology

noncomputable section

variable {α β : Type} {u : Ultrafilter α} {K : α → Set ℝ}

-- The points all of whose neighbourhoods meet almost every member of the family.
private def NearSet (u : Ultrafilter α) (K : α → Set ℝ) :=
  {x | ∀ V ∈ 𝓝 x, ∀ᶠ i in (u : Filter α), (K i ∩ V).Nonempty}

private theorem near_unique (hc : ∀ i, IsPreconnected (K i))
    (h : ∀ x, ∀ᶠ i in (u : Filter α), x ∉ K i) : (NearSet u K).Subsingleton := by
  have h₀ : ∀ x ∈ NearSet u K, ∀ y ∈ NearSet u K, ¬x < y := by
    intro x hx y hy hxy
    obtain ⟨z, hxz, hzy⟩ := exists_between hxy
    obtain ⟨i, ⟨a, ha, ha'⟩, ⟨b, hb, hb'⟩, hi⟩ := ((hx (Iio z) (Iio_mem_nhds hxz)).and
      ((hy (Ioi z) (Ioi_mem_nhds hzy)).and (h z))).exists
    exact hi ((hc i).ordConnected.out ha hb ⟨le_of_lt ha', le_of_lt hb'⟩)
  exact fun x hx y hy => le_antisymm (not_lt.mp (h₀ y hy x hx)) (not_lt.mp (h₀ x hx y hy))

private theorem near_outside {x : ℝ} (h : x ∉ NearSet u K) :
    ∃ V : Set ℝ, IsOpen V ∧ x ∈ V ∧ ∀ᶠ i in (u : Filter α), Disjoint (K i) V := by
  simp only [NearSet, mem_ofPred_eq, not_forall, exists_prop] at h
  obtain ⟨U, hU, hnot⟩ := h
  obtain ⟨V, hv, ho, hx⟩ := mem_nhds_iff.mp hU
  refine ⟨V, ho, hx, ?_⟩
  have he : ∀ᶠ i in (u : Filter α), ¬ (K i ∩ U).Nonempty := by
    rw [← Ultrafilter.frequently_iff_eventually] at hnot
    exact not_frequently.mp hnot
  filter_upwards [he] with i hi
  exact disjoint_left.mpr fun y hy hy' => hi ⟨y, hy, hv hy'⟩

private theorem near_finite {N : ℕ}
    (hC : ∀ i, ∃ C : Fin N → Set ℝ, K i = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j))
    (h : ∀ x, ∀ᶠ i in (u : Filter α), x ∉ K i) : (NearSet u K).Finite := by
  choose C he hc using hC
  have hu : ∀ j : Fin N, (NearSet u (fun i => C i j)).Subsingleton := by
    intro j
    refine near_unique (fun i => hc i j) fun x => ?_
    filter_upwards [h x] with i hi
    rw [he] at hi
    exact fun hx => hi (mem_iUnion.mpr ⟨j, hx⟩)
  refine (finite_iUnion fun j => (hu j).finite).subset ?_
  intro x hx
  by_contra hn
  rw [mem_iUnion, not_exists] at hn
  choose V ho hv hd using fun j => near_outside (hn j)
  have hV : ⋂ j, V j ∈ 𝓝 x := (isOpen_iInter_of_finite ho).mem_nhds (mem_iInter.mpr hv)
  obtain ⟨i, ⟨y, hy, hy'⟩, hi⟩ := ((hx _ hV).and (eventually_all.mpr hd)).exists
  rw [he] at hy
  obtain ⟨j, hj⟩ := mem_iUnion.mp hy
  exact disjoint_left.mp (hi j) hj (mem_iInter.mp hy' j)

private theorem eventually_avoid {U : Set ℝ} (hc : IsCompact U) (hU : Disjoint U (NearSet u K)) :
    ∀ᶠ i in (u : Filter α), Disjoint U (K i) := by
  classical
  have hw : ∀ x : U, ∃ V : Set ℝ, IsOpen V ∧ x.val ∈ V ∧
      ∀ᶠ i in (u : Filter α), Disjoint (K i) V := fun x =>
    near_outside (disjoint_left.mp hU x.property)
  choose V ho hx hd using hw
  obtain ⟨s, hs⟩ := hc.elim_finite_subcover V ho (fun x h => mem_iUnion.mpr ⟨⟨x, h⟩, hx _⟩)
  filter_upwards [s.eventually_all.mpr (fun j _ => hd j)] with i hi
  refine disjoint_left.mpr fun x hu hk => ?_
  obtain ⟨j, hj, hx'⟩ := mem_iUnion₂.mp (hs hu)
  exact disjoint_left.mp (hi j hj) hk hx'

-- For compact line sections with a common bound on the number of connected pieces, an empty
-- pointwise ultralimit forces disjointness for two successively chosen indices.
private theorem disjoint_draws {N : ℕ} (hc : ∀ i, IsCompact (K i))
    (hC : ∀ i, ∃ C : Fin N → Set ℝ, K i = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j))
    (h : ∀ x, ∀ᶠ i in (u : Filter α), x ∉ K i) :
    ∀ᶠ i in (u : Filter α), ∀ᶠ j in (u : Filter α), Disjoint (K i) (K j) := by
  have hf := near_finite hC h
  filter_upwards [hf.eventually_all.mpr (fun x _ => h x)] with i hi
  exact eventually_avoid (hc i) (disjoint_right.mpr hi)

-- For compact line sections that are unions of at most `N` preconnected sets, some point lies in
-- almost every section exactly when almost every two successively chosen sections meet.
private theorem two_draws {N : ℕ} (hc : ∀ i, IsCompact (K i))
    (hC : ∀ i, ∃ C : Fin N → Set ℝ, K i = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j)) :
    (∃ x, ∀ᶠ i in (u : Filter α), x ∈ K i) ↔
      ∀ᶠ i in (u : Filter α), ∀ᶠ j in (u : Filter α), (K i ∩ K j).Nonempty := by
  constructor
  · rintro ⟨x, hx⟩
    exact hx.mono fun i hi => hx.mono fun j hj => ⟨x, hi, hj⟩
  · intro h
    by_contra! hnot
    obtain ⟨i, hi, hi'⟩ := (h.and (disjoint_draws hc hC hnot)).exists
    obtain ⟨j, ⟨x, hx, hx'⟩, hd⟩ := (hi.and hi').exists
    exact disjoint_left.mp hd hx hx'

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter

noncomputable section

variable {ι κ μ : Type} {S T : Set (ι → ℝ)}

-- One existential family agrees with the set on every prescribed finite sample.
def Trace (S : Set (ι → ℝ)) :=
  ∃ (κ : Type) (_ : Fintype κ) (U : Set (ι ⊕ κ → ℝ)), IsExpExistential U ∧
    ∀ A : Set (ι → ℝ), A.Finite → ∃ t : κ → ℝ, ∀ x ∈ A, x ∈ S ↔ Sum.elim x t ∈ U

-- Every exp-existential set has finite traces.
theorem trace_of_existential (hs : IsExpExistential S) : Trace S := by
  refine ⟨Empty, inferInstance, _, hs.preimage Sum.inl, fun _ _ => ⟨isEmptyElim, ?_⟩⟩
  intro x _; simp

-- Coordinate substitutions preserve finite traces.
private theorem Trace.preimage (h : Trace S) (f : ι → μ) :
    Trace ((fun z : μ → ℝ => z ∘ f) ⁻¹' S) := by
  obtain ⟨κ, inst, U, hu, hs⟩ := h
  refine ⟨κ, inst, _, hu.preimage (Sum.map f id), fun A ha => ?_⟩
  obtain ⟨t, ht⟩ := hs _ (ha.image (fun z => z ∘ f))
  refine ⟨t, fun x hx => ?_⟩
  have he : Sum.elim x t ∘ Sum.map f id = Sum.elim (x ∘ f) t := by
    funext i; cases i <;> rfl
  rw [mem_preimage, mem_preimage, he]
  exact ht _ (mem_image_of_mem _ hx)

-- The union of two sets with finite traces has finite traces.
theorem Trace.union (h : Trace S) (h' : Trace T) : Trace (S ∪ T) := by
  obtain ⟨κ, inst, U, hu, hs⟩ := h
  obtain ⟨μ, inst', V, hv, ht⟩ := h'
  refine ⟨κ ⊕ μ, inferInstance, _, (hu.preimage (Sum.map id Sum.inl)).union
    (hv.preimage (Sum.map id Sum.inr)), fun A ha => ?_⟩
  obtain ⟨s, hs'⟩ := hs A ha
  obtain ⟨t, ht'⟩ := ht A ha
  refine ⟨Sum.elim s t, fun x hx => ?_⟩
  have h₁ : Sum.elim x (Sum.elim s t) ∘ Sum.map id Sum.inl = Sum.elim x s := by
    funext i; cases i <;> rfl
  have h₂ : Sum.elim x (Sum.elim s t) ∘ Sum.map id Sum.inr = Sum.elim x t := by
    funext i; cases i <;> rfl
  simp only [mem_union, mem_preimage, h₁, h₂, hs' _ hx, ht' _ hx]

-- Substituting trace families into another trace family still uses just one finite tuple.
theorem trace_flatten {U : Set (ι ⊕ κ → ℝ)} [Finite κ] (h : Trace U)
    (hs : ∀ A : Set (ι → ℝ), A.Finite → ∃ t : κ → ℝ, ∀ x ∈ A, x ∈ S ↔ Sum.elim x t ∈ U) :
    Trace S := by
  let _ := Fintype.ofFinite κ
  obtain ⟨μ, inst, V, hv, ht⟩ := h
  refine ⟨κ ⊕ μ, inferInstance, _, hv.preimage (Equiv.sumAssoc ι κ μ), fun A ha => ?_⟩
  obtain ⟨s, hs'⟩ := hs A ha
  obtain ⟨t, ht'⟩ := ht _ (ha.image fun x => Sum.elim x s)
  refine ⟨Sum.elim s t, fun x hx => ?_⟩
  have he : Sum.elim x (Sum.elim s t) ∘ (Equiv.sumAssoc ι κ μ) = Sum.elim (Sum.elim x s) t := by
    funext i; rcases i with (_ | _) | _ <;> rfl
  rw [mem_preimage, he, hs' _ hx]
  exact ht' _ (mem_image_of_mem _ hx)

-- Finite-sample complements for existential families in finitely many variables, with no
-- uniformity demanded of the chosen real parameters.
def TraceComplement : Prop :=
  ∀ (ι : Type) [Finite ι] (S : Set (ι → ℝ)), IsExpExistential S → Trace Sᶜ

-- In finitely many variables, `TraceComplement` gives finite traces of the complement of every set
-- with finite traces.
private theorem Trace.compl [Finite ι] (h : Trace S) (hc : TraceComplement) : Trace Sᶜ := by
  obtain ⟨κ, inst, U, hu, hs⟩ := h
  apply trace_flatten (hc _ _ hu)
  intro A ha
  obtain ⟨s, hs'⟩ := hs _ ha
  exact ⟨s, fun x hx => not_congr (hs' x hx)⟩

-- For finitely many parameters, the one-dimensional sections of an exp-existential set are unions
-- of a uniform number of preconnected sets.
private theorem existential_fibres [Finite ι] {U : Set (ι ⊕ Unit → ℝ)} (hU : IsExpExistential U) :
    ∃ N, ∀ x : ι → ℝ, ∃ C : Fin N → Set ℝ,
      {t | Sum.elim x (fun _ => t) ∈ U} = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j) := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, inst, P, he⟩ := hU
  let τ := (ι ⊕ Unit) ⊕ κ
  let m := Fintype.card τ
  let e : τ ≃ Fin m := Fintype.equivFin _
  let pr := fun z : Vec m => z (e (.inl (.inr ())))
  let p := fun z : Vec m => expPolyEval (renameExp e P) z
  let d := (renameExp e P).totalDegree
  let D := 2 * max d 1
  let H := fun (x : ι → ℝ) (z : Vec m) => p z ^ 2 + ∑ i, (z (e (.inl (.inl i))) - x i) ^ 2
  have hh : ∀ x, Cost Finset.univ D (H x) := fun x =>
    (((Cost.expPoly _).mono (le_max_left d 1)).pow 2).add
      (Cost.sum _ (F := fun i z => (z (e (.inl (.inl i))) - x i) ^ 2) fun i _ =>
        (((Cost.proj _).sub_const _).mono (le_max_right _ _)).pow 2)
  have hN := simple_bound (s := (Finset.univ : Finset (Fin m))) rfl (max 1 (D + D))
  refine ⟨rootBound (Finset.univ : Finset (Fin m)).card m (max 1 (D + D)), fun x => ?_⟩
  obtain ⟨C, hC, hc⟩ := hN.pieces (hh x)
  have hset : {t | Sum.elim x (fun _ => t) ∈ U} = pr '' {z | H x z = 0} := by
    ext t
    rw [he]
    constructor
    · rintro ⟨y, hy⟩
      let z := Sum.elim (Sum.elim x (fun _ : Unit => t)) y
      refine ⟨z ∘ e.symm, ?_, by simp [pr, z]⟩
      have hz : (z ∘ e.symm) ∘ e = z := by funext i; simp
      have h₁ : expPolyEval P z = 0 := hy
      have hp : p (z ∘ e.symm) = 0 := by
        unfold p; rw [expPolyEval_renameExp, hz]; exact h₁
      simp only [mem_ofPred_eq, H, hp]
      simp [z]
    · rintro ⟨z, hz, rfl⟩
      have hnn := fun i (_ : i ∈ (Finset.univ : Finset ι)) =>
        sq_nonneg (z (e (.inl (.inl i))) - x i)
      change p z ^ 2 + ∑ i, (z (e (.inl (.inl i))) - x i) ^ 2 = 0 at hz
      rw [add_eq_zero_iff_of_nonneg (sq_nonneg _) (Finset.sum_nonneg hnn),
        Finset.sum_eq_zero_iff_of_nonneg hnn] at hz
      simp only [sq_eq_zero_iff, Finset.mem_univ, forall_const, sub_eq_zero] at hz
      refine ⟨fun i => z (e (.inr i)), ?_⟩
      have h₁ : Sum.elim (Sum.elim x (fun _ : Unit => pr z)) (fun i => z (e (.inr i))) =
          z ∘ e := by
        funext i; rcases i with (i | ⟨⟩) | i
        · exact (hz.2 i).symm
        · rfl
        · rfl
      rw [h₁, ← expPolyEval_renameExp]; exact hz.1
  rw [hset, hC, image_iUnion]
  exact ⟨fun i => pr '' C i, rfl, fun i => (hc i).image _ (continuous_apply _).continuousOn⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open Set Filter MvPolynomial

noncomputable section

variable {ι κ μ : Type}

private def ballEq [Fintype ι] (z : ι → ℝ) (R : ℝ) := (∑ i, z i ^ 2) ≤ R

private theorem ball_compact [Fintype ι] (R : ℝ) : IsCompact {z : ι → ℝ | ballEq z R} := by
  have he : IsCompact {z : ι → ℝ | ∀ j, z j ∈ Icc (-Real.sqrt R) (Real.sqrt R)} :=
    isCompact_pi_infinite fun _ => isCompact_Icc
  have hc : IsClosed {z : ι → ℝ | ballEq z R} := isClosed_le
    (show Continuous fun z : ι → ℝ => ∑ i, z i ^ 2 by fun_prop) continuous_const
  apply he.of_isClosed_subset hc
  intro z hz i
  have hh := (Finset.single_le_sum (f := fun j => z j ^ 2)
    (fun j _ => sq_nonneg (z j)) (Finset.mem_univ i)).trans (show _ ≤ R from hz)
  exact abs_le.mp (by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt hh)

private theorem existential_le (P Q : MvPolynomial (ι ⊕ ι) ℝ) :
    IsExpExistential {x | expPolyEval P x ≤ expPolyEval Q x} := by
  let f := (Sum.inl : ι → ι ⊕ Unit)
  have h := isExpExistential_zeroLocus
    (renameExp f Q - renameExp f P - X (Sum.inl (Sum.inr ())) ^ 2)
  convert h.exists (μ := Unit) using 1
  ext x
  simp only [mem_ofPred_eq, expPolyEval_sub, expPolyEval_pow, expPolyEval_renameExp,
    f, Sum.elim_comp_inl, expPolyEval_X_inl, Sum.elim_inr, sub_eq_zero]
  constructor
  · intro he
    exact ⟨fun _ => Real.sqrt (expPolyEval Q x - expPolyEval P x),
      (Real.sq_sqrt (sub_nonneg.mpr he)).symm⟩
  · rintro ⟨y, hy⟩; linarith [sq_nonneg (y ())]

-- A bound on the sum of squares of any finite tuple of coordinate functions is existential.
private theorem existential_ball [Fintype μ] (π : μ → ι) (j : ι) :
    IsExpExistential {z : ι → ℝ | ballEq (z ∘ π) (z j)} := by
  let P : MvPolynomial (ι ⊕ ι) ℝ := ∑ i, X (Sum.inl (π i)) ^ 2
  convert existential_le P (X (Sum.inl j)) using 1
  ext z; simp [P, ballEq, expPolyEval]

private def cuttingMap : ((ι ⊕ Unit) ⊕ κ) ⊕ μ → ((ι ⊕ κ ⊕ Unit) ⊕ Unit) ⊕ μ :=
  Sum.elim (Sum.elim (Sum.elim (fun i => .inl (.inl (.inl i))) (fun i => .inl (.inr i)))
    (fun i => .inl (.inl (.inr (.inl i))))) Sum.inr

private def auxMap : Unit ⊕ μ → ((ι ⊕ κ ⊕ Unit) ⊕ Unit) ⊕ μ :=
  Sum.elim (fun i => .inl (.inr i)) Sum.inr

private def restrictFamily [Fintype μ]
    (P : MvPolynomial ((((ι ⊕ Unit) ⊕ κ) ⊕ μ) ⊕ (((ι ⊕ Unit) ⊕ κ) ⊕ μ)) ℝ) :
    Set ((ι ⊕ κ ⊕ Unit) ⊕ Unit → ℝ) :=
  {z | ∃ y : μ → ℝ, expPolyEval P (Sum.elim z y ∘ cuttingMap) = 0 ∧
    ballEq (Sum.elim z y ∘ auxMap) (z (.inl (.inr (.inr ())))) }

private theorem restrict_existential [Fintype μ]
    (P : MvPolynomial ((((ι ⊕ Unit) ⊕ κ) ⊕ μ) ⊕ (((ι ⊕ Unit) ⊕ κ) ⊕ μ)) ℝ) :
    IsExpExistential (restrictFamily P) := by
  exact (((isExpExistential_zeroLocus P).preimage cuttingMap).inter
    (existential_ball auxMap (.inl (.inl (.inr (.inr ())))))).exists

private theorem restrict_iff [Fintype μ]
    (P : MvPolynomial ((((ι ⊕ Unit) ⊕ κ) ⊕ μ) ⊕ (((ι ⊕ Unit) ⊕ κ) ⊕ μ)) ℝ)
    (x : ι → ℝ) (t : κ → ℝ) (r R : ℝ) :
    Sum.elim (Sum.elim x (Sum.elim t (fun _ => R))) (fun _ => r) ∈ restrictFamily P ↔
      ∃ y : μ → ℝ, expPolyEval P (Sum.elim (Sum.elim (Sum.elim x (fun _ => r)) t) y) = 0 ∧
        ballEq (Sum.elim (fun _ : Unit => r) y) R := by
  apply exists_congr
  intro y
  let z := Sum.elim (Sum.elim x (Sum.elim t (fun _ : Unit => R))) (fun _ : Unit => r)
  have h₁ : Sum.elim z y ∘ cuttingMap = Sum.elim (Sum.elim (Sum.elim x
      (fun _ : Unit => r)) t) y := by
    funext i; rcases i with ((i | i) | i) | i <;> rfl
  have h₂ : Sum.elim z y ∘ auxMap = Sum.elim (fun _ : Unit => r) y := by
    funext i; cases i <;> rfl
  change expPolyEval P (Sum.elim z y ∘ cuttingMap) = 0 ∧ ballEq (Sum.elim z y ∘ auxMap) R ↔ _
  rw [h₁, h₂]

private theorem restrict_compact [Finite ι] [Finite κ] [Fintype μ]
    (P : MvPolynomial ((((ι ⊕ Unit) ⊕ κ) ⊕ μ) ⊕ (((ι ⊕ Unit) ⊕ κ) ⊕ μ)) ℝ)
    (x : ι → ℝ) (t : κ → ℝ) (R : ℝ) :
    IsCompact {r : ℝ | Sum.elim (Sum.elim x (Sum.elim t (fun _ => R))) (fun _ => r) ∈
      restrictFamily P} := by
  let f := fun w : Unit ⊕ μ → ℝ =>
    Sum.elim (Sum.elim (Sum.elim x (w ∘ Sum.inl)) t) (w ∘ Sum.inr)
  have hf : Continuous f := by
    apply continuous_pi
    rintro (((i|i)|i)|i)
    · exact continuous_const
    · exact continuous_apply _
    · exact continuous_const
    · exact continuous_apply _
  have h := ((ball_compact (ι := Unit ⊕ μ) R).inter_right
    (isClosed_eq ((continuous_expPolyEval P).comp hf) (continuous_const (y := (0 : ℝ))))).image
      (continuous_apply (Sum.inl ()))
  convert h using 1
  ext r
  rw [mem_ofPred_eq, restrict_iff]
  constructor
  · rintro ⟨y, hy, hb⟩
    exact ⟨Sum.elim (fun _ => r) y, ⟨hb, hy⟩, rfl⟩
  · rintro ⟨w, ⟨hb, he⟩, rfl⟩
    have hw : (fun _ : Unit => w (.inl ())) = w ∘ Sum.inl := by funext i; cases i; rfl
    refine ⟨w ∘ Sum.inr, ?_⟩
    dsimp only
    rw [hw, Sum.elim_comp_inl_inr]
    exact ⟨he, hb⟩

-- A set with finite traces in finitely many parameters and one more variable has traces by a family
-- with compact line sections, unions of a uniform number of preconnected sets.
private theorem compact_trace [Finite ι] {S : Set (ι ⊕ Unit → ℝ)} (h : Trace S) :
    ∃ (κ : Type) (_ : Fintype κ) (U : Set ((ι ⊕ κ) ⊕ Unit → ℝ)) (N : ℕ),
      IsExpExistential U ∧ (∀ x : ι ⊕ κ → ℝ, IsCompact {r : ℝ | Sum.elim x (fun _ => r) ∈ U}) ∧
      (∀ x : ι ⊕ κ → ℝ, ∃ C : Fin N → Set ℝ,
        {r | Sum.elim x (fun _ => r) ∈ U} = ⋃ j, C j ∧ ∀ j, IsPreconnected (C j)) ∧
      ∀ A : Set (ι ⊕ Unit → ℝ), A.Finite → ∃ t : κ → ℝ, ∀ z ∈ A,
        z ∈ S ↔ Sum.elim (Sum.elim (z ∘ Sum.inl) t) (z ∘ Sum.inr) ∈ U := by
  classical
  let _ := Fintype.ofFinite ι
  obtain ⟨κ, inst, _, ⟨μ, inst', P, rfl⟩, hS⟩ := h
  obtain ⟨N, hN⟩ := existential_fibres (restrict_existential P)
  refine ⟨κ ⊕ Unit, inferInstance, _, N, restrict_existential P, ?_, hN, ?_⟩
  · intro x
    have he : Sum.elim (x ∘ Sum.inl) (Sum.elim (fun i => x (.inr (.inl i)))
        (fun _ : Unit => x (.inr (.inr ())))) = x := by
      funext i; rcases i with i | i | ⟨⟩ <;> rfl
    exact he ▸ restrict_compact P (x ∘ Sum.inl) (fun i => x (.inr (.inl i))) (x (.inr (.inr ())))
  · intro A ha
    obtain ⟨t, ht⟩ := hS A ha
    have hp : ∀ z ∈ A ∩ S, ∃ y, expPolyEval P (Sum.elim (Sum.elim z t) y) = 0 :=
      fun z hz => (ht z hz.1).mp hz.2
    choose! y hy using hp
    let b := fun z : ι ⊕ Unit → ℝ => ∑ i, (Sum.elim (z ∘ Sum.inr) (y z) i) ^ 2
    obtain ⟨R, hR⟩ := (ha.image b).bddAbove
    refine ⟨Sum.elim t (fun _ => R), fun z hz => ?_⟩
    have he : (fun _ : Unit => z (.inr ())) = z ∘ Sum.inr := by funext i; cases i; rfl
    rw [← he, restrict_iff, he, Sum.elim_comp_inl_inr]
    exact ⟨fun hs => ⟨y z, hy z ⟨hz, hs⟩, hR (mem_image_of_mem b hz)⟩,
      fun ⟨w, hw, _⟩ => (ht z hz).mpr ⟨w, hw⟩⟩

private theorem trace_filter {S : Set (ι ⊕ Unit → ℝ)} {U : Set ((ι ⊕ κ) ⊕ Unit → ℝ)}
    (h : ∀ A : Set (ι ⊕ Unit → ℝ), A.Finite → ∃ t : κ → ℝ, ∀ z ∈ A,
      z ∈ S ↔ Sum.elim (Sum.elim (z ∘ Sum.inl) t) (z ∘ Sum.inr) ∈ U) :
    ∃ u : Ultrafilter (κ → ℝ), ∀ x : ι → ℝ, ∀ r : ℝ,
      Sum.elim x (fun _ => r) ∈ S ↔
        ∀ᶠ t in (u : Filter _), Sum.elim (Sum.elim x t) (fun _ => r) ∈ U := by
  classical
  let E := Finset (ι ⊕ Unit → ℝ)
  choose t ht using fun a : E => h a a.finite_toSet
  let u := Ultrafilter.of (atTop : Filter E)
  refine ⟨u.map t, fun x r => ?_⟩
  let z := Sum.elim x (fun _ : Unit => r)
  have he : ∀ᶠ a in (u : Filter E), z ∈ S ↔ Sum.elim (Sum.elim x (t a)) (fun _ => r) ∈ U := by
    filter_upwards [((eventually_ge_atTop ({z} : E)).filter_mono (Ultrafilter.of_le _))] with a ha
    have hz : z ∈ a := ha (Finset.mem_singleton_self _)
    simpa only [z, Sum.elim_comp_inl, Sum.elim_comp_inr] using ht a z hz
  change z ∈ S ↔ ∀ᶠ a in (u : Filter E), Sum.elim (Sum.elim x (t a)) (fun _ => r) ∈ U
  exact ⟨fun hz => he.mono fun _ h => h.mp hz, fun h => by
    obtain ⟨a, h₁, h₂⟩ := (he.and h).exists
    exact h₁.mpr h₂⟩

-- With finitely many remaining coordinates, finite traces are closed under eliminating one real
-- variable.
private theorem Trace.exists_one [Finite ι] {S : Set (ι ⊕ Unit → ℝ)} (h : Trace S) :
    Trace {x | ∃ r : ℝ, Sum.elim x (fun _ => r) ∈ S} := by
  classical
  obtain ⟨κ, inst, U, N, hu, hc, hN, hs⟩ := compact_trace h
  obtain ⟨u, hl⟩ := trace_filter hs
  let A := fun (x : ι → ℝ) (t : κ → ℝ) => {r | Sum.elim (Sum.elim x t) (fun _ => r) ∈ U}
  let f := fun (i : κ → κ ⊕ κ) =>
    Sum.map (Sum.map (id : ι → ι) i) (id : Unit → Unit)
  let V := (hu.preimage (f Sum.inl)).inter (hu.preimage (f Sum.inr))
  refine ⟨κ ⊕ κ, inferInstance, _, V.exists, fun B hb => ?_⟩
  have hlim : ∀ x, (∃ r : ℝ, Sum.elim x (fun _ => r) ∈ S) ↔
      ∀ᶠ s in (u : Filter _), ∀ᶠ t in (u : Filter _), (A x s ∩ A x t).Nonempty := by
    intro x
    simp_rw [hl x]
    exact two_draws (K := A x) (u := u) (fun _ => hc _) (fun _ => hN _)
  have hchoice : ∀ᶠ s in (u : Filter _), ∀ x ∈ B, ∀ᶠ t in (u : Filter _),
      (∃ r : ℝ, Sum.elim x (fun _ => r) ∈ S) ↔ (A x s ∩ A x t).Nonempty := by
    refine hb.eventually_all.mpr fun x _ => ?_
    by_cases h' : ∃ r : ℝ, Sum.elim x (fun _ => r) ∈ S
    · exact ((hlim x).mp h').mono fun s h => h.mono fun _ ht => iff_of_true h' ht
    · have hn := mt (hlim x).mpr h'
      have hneg := Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hn)
      exact hneg.mono fun s hh => (Ultrafilter.frequently_iff_eventually.mp
        (not_eventually.mp hh)).mono fun _ h => iff_of_false h' h
  obtain ⟨s, hs⟩ := hchoice.exists
  obtain ⟨t, ht⟩ := (hb.eventually_all.mpr hs).exists
  refine ⟨Sum.elim s t, fun x hx => ?_⟩
  rw [mem_ofPred_eq, ht x hx, mem_ofPred_eq]
  have hl₁ : ∀ r : Unit → ℝ, Sum.elim (Sum.elim x (Sum.elim s t)) r ∘ f Sum.inl =
      Sum.elim (Sum.elim x s) r := by
    intro r; funext i; rcases i with (i | i) | i <;> rfl
  have hl₂ : ∀ r : Unit → ℝ, Sum.elim (Sum.elim x (Sum.elim s t)) r ∘ f Sum.inr =
      Sum.elim (Sum.elim x t) r := by
    intro r; funext i; rcases i with (i | i) | i <;> rfl
  simp only [mem_inter_iff, mem_preimage, hl₁, hl₂]
  constructor
  · rintro ⟨r, hr⟩; exact ⟨fun _ => r, hr⟩
  · rintro ⟨r, hr⟩
    have he : (fun _ : Unit => r ()) = r := by funext j; cases j; rfl
    exact ⟨r (), by simp only [A, mem_inter_iff, mem_ofPred_eq, he]; exact hr⟩

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal

namespace MathlibExt.ModelTheory.WilkiesConjecture.Internal

open MathlibExt.ModelTheory.WilkiesConjectureWanted.WilkiesConjecture
open FirstOrder Language Set

noncomputable section

private theorem trace_bounded (hc : TraceComplement) {α : Type} [Finite α] {n : ℕ}
    (φ : (expRing[[(Set.univ : Set ℝ)]]).BoundedFormula α n) :
    Trace {w : α ⊕ Fin n → ℝ | φ.Realize (w ∘ Sum.inl) (w ∘ Sum.inr)} := by
  induction φ with
  | falsum => simpa [BoundedFormula.Realize] using trace_of_existential isExpExistential_empty
  | @equal n t₁ t₂ =>
    have h := ((isExpExistential_term_graph t₁).inter (isExpExistential_term_graph t₂)).exists
      (μ := Unit)
    apply trace_of_existential
    convert h using 1
    ext w
    simp only [mem_ofPred_eq, mem_inter_iff, BoundedFormula.Realize, Sum.elim_comp_inl_inr,
      Sum.elim_inr, Sum.elim_comp_inl]
    exact ⟨fun he => ⟨fun _ => t₁.realize w, rfl, he⟩, fun ⟨_, h₁, h₂⟩ => h₁.symm.trans h₂⟩
  | rel R ts => rcases R with (R|R)|R <;> exact R.elim
  | imp φ ψ ih jh =>
    convert (ih.compl hc).union jh using 1
    ext w
    simp only [mem_ofPred_eq, mem_union, mem_compl_iff, BoundedFormula.realize_imp]
    tauto
  | @all n φ ih =>
    let σ : α ⊕ Fin (n + 1) → (α ⊕ Fin n) ⊕ Unit :=
      Sum.elim (fun a => Sum.inl (Sum.inl a))
        (fun j => Fin.lastCases (Sum.inr ()) (fun i => Sum.inl (Sum.inr i)) j)
    have key : ∀ (w : α ⊕ Fin n → ℝ) (a : ℝ),
        (Sum.elim w (fun _ : Unit => a)) ∘ σ =
          Sum.elim (w ∘ Sum.inl) (Fin.snoc (w ∘ Sum.inr) a) := by
      intro w a; funext v
      rcases v with b | j
      · rfl
      · refine Fin.lastCases ?_ (fun i => ?_) j <;> simp [σ]
    convert (((ih.compl hc).preimage σ).exists_one.compl hc) using 1
    ext w
    simp only [mem_ofPred_eq, mem_compl_iff, mem_preimage, not_exists, not_not,
      BoundedFormula.realize_all, key, Sum.elim_comp_inl, Sum.elim_comp_inr]

-- If complements of exp-existential sets have finite traces, so has every set definable in the real
-- exponential field.
private theorem trace_definable (hc : TraceComplement) {n : ℕ} {X : Set (Vec n)}
    (h : IsRExpDefinable X) :
    Trace X := by
  obtain ⟨φ, rfl⟩ := h
  have h' := (trace_bounded hc φ).preimage (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)
  convert h' using 1
  ext x
  simp only [mem_ofPred_eq, mem_preimage]
  unfold Formula.Realize
  rw [show (x ∘ (Sum.elim id Fin.elim0 : Fin n ⊕ Fin 0 → Fin n)) ∘ Sum.inl = x from rfl]
  constructor <;> intro h <;> convert h using 2

-- A set with finite traces has a sample format with one test and fixed dimension and degree.
private theorem Trace.sampleFormat {n : ℕ} {X : Set (Vec n)} (hx : Trace X) :
    ∃ m d, SampleFormat X m 1 d := by
  classical
  obtain ⟨κ, inst, U, ⟨μ, inst', P, he⟩, ht⟩ := hx
  let m := Fintype.card (Fin n ⊕ μ)
  let e : Fin n ⊕ μ ≃ Fin m := Fintype.equivFin _
  let π := fun i : Fin n => e (.inl i)
  let f := fun (t : κ → ℝ) (z : Vec m) =>
    Sum.elim (Sum.elim (z ∘ π) t) (fun i : μ => z (e (.inr i)))
  let F := fun (t : κ → ℝ) (z : Vec m) => expPolyEval P (f t z)
  have hF : ∀ t, Cost Finset.univ P.totalDegree (F t) := by
    intro t
    apply Cost.eval P (fun z => Sum.elim (f t z) (Real.exp ∘ f t z))
    rintro (((i|i)|i)|((i|i)|i))
    · exact .proj (π i)
    · exact .constant (t i)
    · exact .proj (e (.inr i))
    · exact .exp (Finset.mem_univ (π i))
    · exact .constant (Real.exp (t i))
    · exact .exp (Finset.mem_univ (e (.inr i)))
  refine ⟨m, P.totalDegree, fun A ha => ?_⟩
  obtain ⟨t, ht'⟩ := ht A ha
  refine ⟨_, Presentation.format ⟨π, F t, hF t, rfl⟩, fun x hx => ?_⟩
  rw [ht' x hx, he]
  constructor
  · rintro ⟨y, hy⟩
    let z := Sum.elim x y ∘ e.symm
    have h₀ : z ∘ π = x := by funext i; simp [z, π]
    have h₁ : (fun i : μ => z (e (.inr i))) = y := by funext i; simp [z]
    exact ⟨z, by simp only [mem_ofPred_eq, F, f, h₀, h₁]; exact hy, h₀⟩
  · rintro ⟨z, hz, rfl⟩
    exact ⟨fun i => z (e (.inr i)), hz⟩

-- Every set with finite traces satisfies `PolylogBound`.
private theorem Trace.polylog {n : ℕ} {X : Set (Vec n)} (h : Trace X) : PolylogBound X := by
  obtain ⟨m, d, hX⟩ := h.sampleFormat
  obtain ⟨B, hB, hcount⟩ := uniform_all n m _ _ (Growth.const 1) (Growth.const d)
  exact polylog_of_finite_bound hB fun g H _ ha _ =>
    (encard_le_encard ha).trans (hcount g H X hX)

-- If complements of exp-existential sets have finite traces, every set definable in the real
-- exponential field satisfies `PolylogBound`.
theorem polylog_of_traceComplement (hc : TraceComplement) {n : ℕ} {X : Set (Vec n)}
    (h : IsRExpDefinable X) : PolylogBound X := (trace_definable hc h).polylog

end

end MathlibExt.ModelTheory.WilkiesConjecture.Internal
