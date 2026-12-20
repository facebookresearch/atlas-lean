/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.SetTheory.Determinacy.GaleStewart
public import Mathlib.MeasureTheory.Measure.NullMeasurable
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Measure.Regular

/-!
# Measurability from determinacy

We play a symmetric covering game. Each player names an open set of measure less than half
of the available mass; a larger request is ignored. A Borel function selects a point outside
both sets. The outcomes consistent with a fixed winning strategy form an analytic set on the
winning side of the payoff. This set cannot be null: otherwise the opponent could cover it with
a single open set. Applying this argument to the overlap of the measurable hulls of a payoff
and its complement shows that the overlap is null.

## References

* [Y. N. Moschovakis, *Descriptive Set Theory* (2nd ed., Exercises 6A.17–6A.18,
  pp. 228–229)][moschovakis2009descriptive]. The game above uses open covers for both players
  rather than Harrington's game in Exercise 6A.17.
* Original attribution in Exercise 6A.18: [J. Mycielski and S. Świerczkowski, *On the Lebesgue
  measurability and the axiom of determinateness* (pp. 67–71)][mycielski1964measurability]
  (not read; unverified).
-/

open Set MeasureTheory MathlibExt.SetTheory.Determinacy

namespace MathlibExt.SetTheory.DeterminacyWanted

private abbrev Space := ℕ → ℕ

private def cell (p : List ℕ) : Set Space := {x | history x p.length = p}

private lemma cell_nil : cell [] = univ := by ext; simp [cell, history]

private lemma cell_succ (p : List ℕ) : cell p = ⋃ k, cell (p ++ [k]) := by
  ext x
  simp only [cell, mem_ofPred_eq, mem_iUnion, List.length_append, List.length_singleton,
    history_succ]
  constructor
  · intro h
    exact ⟨x p.length, by rw [h]⟩
  · rintro ⟨k, h⟩
    simpa using congrArg List.dropLast h

private lemma cell_history (x : Space) (n : ℕ) : cell (history x n) = PiNat.cylinder x n := by
  ext y
  simp only [cell, mem_ofPred_eq, length_history, history_eq_history_iff, PiNat.mem_cylinder_iff]

private lemma cell_open (p : List ℕ) : IsOpen (cell p) := by
  rcases (cell p).eq_empty_or_nonempty with h | ⟨x, hx⟩
  · simp [h]
  · change history x p.length = p at hx
    rw [← hx, cell_history]
    exact PiNat.isOpen_cylinder _ _ _

private lemma cell_basis {U : Set Space} (hU : IsOpen U) {x : Space} (hx : x ∈ U) :
    ∃ n, cell (history x n) ⊆ U := by
  obtain ⟨_, ⟨z, n, rfl⟩, hz, h⟩ :=
    (PiNat.isTopologicalBasis_cylinders (fun _ => ℕ)).exists_subset_of_mem_open hx hU
  refine ⟨n, ?_⟩
  rw [cell_history]
  exact fun y hy => h (PiNat.mem_cylinder_iff.mpr fun i hi =>
    (PiNat.mem_cylinder_iff.mp hy i hi).trans (PiNat.mem_cylinder_iff.mp hz i hi))

private lemma exists_branch {P : List ℕ → Prop} (h₀ : P [])
    (hs : ∀ p, P p → ∃ k, P (p ++ [k])) : ∃ y : Space, ∀ n, P (history y n) := by
  choose! next hnext using hs
  let y := play next next
  refine ⟨y, fun n => ?_⟩
  induction n with
  | zero => simpa [history] using h₀
  | succ n ih =>
    rw [history_succ, show y n = next (history y n) by simp [y, play_eq next next n]]
    exact hnext _ ih

-- A measurable hull is contained almost everywhere in every measurable superset.
private lemma hull_min (μ : Measure Space) [IsFiniteMeasure μ] {A B : Set Space}
    (hB : MeasurableSet B) (h : A ⊆ B) : toMeasurable μ A ≤ᵐ[μ] B := by
  rw [ae_subset, sdiff_eq, Measure.measure_toMeasurable_inter hB.compl (measure_ne_top _ _)]
  rw [← sdiff_eq, sdiff_eq_empty.mpr h, measure_empty]

-- Along a branch, continuity determines every coordinate of a point in all the image closures.
private lemma eq_of_image_closures {f : Space → Space} (hf : Continuous f) {x y : Space}
    (hx : ∀ n, x ∈ closure (f '' cell (history y n))) : f y = x := by
  funext i
  let V : Set Space := (fun z : Space => z i) ⁻¹' {f y i}
  have hV : IsClopen V := (isClopen_discrete _).preimage (continuous_apply i)
  obtain ⟨n, hn⟩ := cell_basis (hV.isOpen.preimage hf) (show y ∈ f ⁻¹' V from rfl)
  exact ((closure_minimal (image_subset_iff.mpr hn) hV.isClosed (hx n)) : x i = f y i).symm

-- Outside one null set, each point in the hull at a node lies in the hull of a child
-- and in the closure of the actual image. Following the children recovers a preimage.
private lemma analytic_nullMeasurable {A : Set Space} (hA : AnalyticSet A)
    (μ : Measure Space) [IsFiniteMeasure μ] : NullMeasurableSet A μ := by
  obtain ⟨Y, _, _, g, hg, rfl⟩ := analyticSet_iff_exists_polishSpace_range.mp hA
  cases isEmpty_or_nonempty Y
  · rw [range_eq_empty]
    exact nullMeasurableSet_empty
  obtain ⟨e, he, hsurj⟩ := PolishSpace.exists_nat_nat_continuous_surjective Y
  let f := g ∘ e
  have hf : Continuous f := hg.comp he
  rw [← hsurj.range_comp g]
  let R := fun p => f '' cell p
  let H := fun p => toMeasurable μ (R p)
  have hc (p) : H p ≤ᵐ[μ] closure (R p) := hull_min μ isClosed_closure.measurableSet subset_closure
  have hs (p) : H p ≤ᵐ[μ] ⋃ k, H (p ++ [k]) := by
    apply hull_min μ (MeasurableSet.iUnion fun _ => measurableSet_toMeasurable _ _)
    change f '' cell p ⊆ _
    rw [cell_succ p, image_iUnion]
    exact iUnion_mono fun k => subset_toMeasurable μ (R (p ++ [k]))
  have hroot : R [] = range f := by simp [R, cell_nil]
  refine (measurableSet_toMeasurable μ (R [])).nullMeasurableSet.congr ?_
  filter_upwards [ae_all_iff.mpr hc, ae_all_iff.mpr hs] with x hcx hsx
  change x ∈ H [] ↔ x ∈ range f
  constructor
  · intro hx
    obtain ⟨y, hy⟩ := exists_branch (P := fun p => x ∈ H p) hx
      (fun p hp => mem_iUnion.mp (hsx p hp))
    exact ⟨y, eq_of_image_closures hf fun n => hcx _ (hy n)⟩
  · rw [← hroot]
    exact fun hx => subset_toMeasurable μ _ hx

-- Borel dependence of a branch on parameters when each move at a fixed position is Borel.
private lemma measurable_branch {next : Space → List ℕ → ℕ}
    (hm : ∀ p, Measurable fun z => next z p) : Measurable fun z => play (next z) (next z) := by
  apply Measurable.of_eval
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    let step : Space × (Fin n → ℕ) → ℕ := fun a => next a.1 (List.ofFn a.2)
    have hstep : Measurable step := measurable_from_prod_countable_left fun v => hm (List.ofFn v)
    have h := hstep.comp (measurable_id.prodMk (Measurable.of_eval fun i => ih i i.isLt))
    simpa only [play_eq (next _) (next _) n, ite_self, history] using! h

-- Select a point in a nonnull closed section by descending through positive-measure cells.
private lemma select_closed (μ : Measure Space) [IsFiniteMeasure μ] (F : Space → Set Space)
    (hm : MeasurableSet {a : Space × Space | a.2 ∈ F a.1}) (hc : ∀ z, IsClosed (F z))
    (hn : ∀ z, μ (F z) ≠ 0) : ∃ f : Space → Space, Measurable f ∧ ∀ z, f z ∈ F z := by
  classical
  let mass := fun z p => μ (F z ∩ cell p)
  have hmass (p) : Measurable fun z => mass z p :=
    measurable_measure_prodMk_left (hm.inter (measurable_snd (cell_open p).measurableSet))
  let P := fun z p k => mass z p = 0 ∨ mass z (p ++ [k]) ≠ 0
  have hP (p z) : ∃ k, P z p k := by
    by_contra! h
    have hz : ∀ k, mass z (p ++ [k]) = 0 := fun k => not_not.mp fun hk => h k (Or.inr hk)
    apply h 0 (Or.inl ?_)
    simpa only [mass, cell_succ p, inter_iUnion] using! measure_iUnion_null hz
  let next := fun z p => Nat.find (hP p z)
  let f := fun z => play (next z) (next z)
  refine ⟨f, measurable_branch (fun p => measurable_find (hP p) fun k =>
    (measurableSet_eq_fun (hmass p) measurable_const).union
      (measurableSet_eq_fun (hmass (p ++ [k])) measurable_const).compl), fun z => ?_⟩
  have hpos (n) : mass z (history (f z) n) ≠ 0 := by
    induction n with
    | zero => simpa [mass, history, cell_nil] using hn z
    | succ n ih =>
      rw [history_succ, show f z n = next z (history (f z) n) by simp [f, play_eq _ _ n]]
      exact (Nat.find_spec (hP _ _)).resolve_left ih
  by_contra hx
  obtain ⟨n, h⟩ := cell_basis (hc z).isOpen_compl hx
  exact hpos n (by simp [mass, disjoint_left.mpr (fun x hx hx' => h hx' hx) |>.inter_eq])

-- A player's moves give the characteristic function of a collection of basic open sets.
private def named (j : ℕ) (z : Space) : Set Space :=
  ⋃ p : List ℕ, ⋃ (_ : z (2 * Encodable.encode p + j) ≠ 0), cell p

private lemma named_open (j) (z) : IsOpen (named j z) :=
  isOpen_iUnion fun p => isOpen_iUnion fun _ => cell_open p

private lemma named_borel (j) : MeasurableSet {a : Space × Space | a.2 ∈ named j a.1} := by
  have h : {a : Space × Space | a.2 ∈ named j a.1} = ⋃ p : List ℕ,
      {z : Space | z (2 * Encodable.encode p + j) ≠ 0} ×ˢ cell p := by
    ext; simp [named]
  rw [h]
  exact MeasurableSet.iUnion fun p => ((measurableSet_eq_fun (measurable_pi_apply _)
    measurable_const).compl.prod (cell_open p).measurableSet)

private noncomputable def nameOpen (U : Set Space) (n : ℕ) : ℕ := by
  classical
  exact if ∃ p : List ℕ, Encodable.encode p = n ∧ cell p ⊆ U then 1 else 0

private lemma named_of_follows {U : Set Space} (hU : IsOpen U) {j : ℕ} (hj : j < 2) {z : Space}
    (hz : Follows j (fun p => nameOpen U (p.length / 2)) z) : named j z = U := by
  classical
  have h (p : List ℕ) : z (2 * Encodable.encode p + j) ≠ 0 ↔ cell p ⊆ U := by
    rw [hz _ (by omega)]
    simp only [length_history]
    rw [show (2 * Encodable.encode p + j) / 2 =
      Encodable.encode p by omega]
    simp [nameOpen, Encodable.encode_injective.eq_iff]
  ext x
  simp only [named, mem_iUnion, exists_prop, h]
  constructor
  · rintro ⟨p, hp, hx⟩
    exact hp hx
  · intro hx
    obtain ⟨n, hn⟩ := cell_basis hU hx
    exact ⟨history x n, hn, by simp [cell, length_history]⟩

-- Oversized requests are ignored. Each player can therefore exclude any particular small
-- open set simply by naming it, independently of the other player's moves.
private lemma avoiding_game (μ : Measure Space) [IsFiniteMeasure μ] (hμ : μ univ ≠ 0) :
    ∃ f : Space → Space, Measurable f ∧ ∀ j < 2, ∀ U : Set Space, IsOpen U →
      μ U < μ univ / 2 → ∀ z, Follows j (fun p => nameOpen U (p.length / 2)) z → f z ∉ U := by
  classical
  let b := μ univ / 2
  have hb : 0 < b := ENNReal.div_pos hμ (by simp)
  let D := fun j z => if μ (named j z) < b then named j z else ∅
  have hDo (j z) : IsOpen (D j z) := by dsimp [D]; split <;> simp [named_open]
  have hDb (j z) : μ (D j z) < b := by dsimp [D]; split <;> simp_all
  have hDm (j) : MeasurableSet {a : Space × Space | a.2 ∈ D j a.1} := by
    have hm : Measurable fun z => μ (named j z) := measurable_measure_prodMk_left (named_borel j)
    have hsmall : MeasurableSet {z | μ (named j z) < b} := measurableSet_lt hm measurable_const
    convert (measurable_fst hsmall).inter (named_borel j) using 1
    ext a
    simp [D, and_comm]
  let F := fun z => (D 0 z ∪ D 1 z)ᶜ
  have hpos (z) : μ (F z) ≠ 0 := by
    have hlt : μ (D 0 z ∪ D 1 z) < μ univ := calc
      _ ≤ μ (D 0 z) + μ (D 1 z) := measure_union_le _ _
      _ < b + b := ENNReal.add_lt_add (hDb 0 z) (hDb 1 z)
      _ = μ univ := ENNReal.add_halves _
    change μ (D 0 z ∪ D 1 z)ᶜ ≠ 0
    rw [measure_compl ((hDo _ _).union (hDo _ _)).measurableSet (measure_ne_top _ _)]
    exact (tsub_pos_of_lt hlt).ne'
  obtain ⟨f, hf, hmem⟩ := select_closed μ F ((hDm 0).union (hDm 1)).compl
    (fun z => ((hDo 0 z).union (hDo 1 z)).isClosed_compl) hpos
  refine ⟨f, hf, fun j hj U hU hlt z hz hx => ?_⟩
  have he : D j z = U := by simp [D, named_of_follows hU hj hz, b, hlt]
  have h : f z ∈ D j z := he ▸ hx
  rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
  · exact hmem z (Or.inl h)
  · exact hmem z (Or.inr h)

private lemma follows_borel (j : ℕ) (σ : List ℕ → ℕ) :
    MeasurableSet {z : Space | Follows j σ z} := by
  have he : {z : Space | Follows j σ z} = ⋂ p : List ℕ, ⋂ (_ : p.length % 2 = j),
      (cell p)ᶜ ∪ {z | z p.length = σ p} := by
    ext z
    simp only [mem_ofPred_eq, mem_iInter, mem_union, mem_compl_iff]
    constructor
    · intro hz p hp
      by_cases h : z ∈ cell p
      · exact Or.inr (by simpa only [show history z p.length = p from h] using hz p.length hp)
      · exact Or.inl h
    · intro h n hn
      have hx := h (history z n) (by simpa only [length_history] using hn)
      simpa [cell, length_history] using hx
  rw [he]
  exact MeasurableSet.iInter fun p => MeasurableSet.iInter fun _ =>
    (cell_open p).measurableSet.compl.union (measurableSet_eq_fun (measurable_pi_apply p.length)
      measurable_const)

-- Fixing either player's strategy leaves a positive-measure analytic set of possible outcomes.
private lemma positive_outcomes (μ : Measure Space) [IsFiniteMeasure μ] (hμ : μ univ ≠ 0)
    {S : Set Space} (hd : ∀ f : Space → Space, Measurable f → Determined (f ⁻¹' S)) :
    ∃ B : Set Space, MeasurableSet B ∧ μ B ≠ 0 ∧ (B ⊆ S ∨ B ⊆ Sᶜ) := by
  obtain ⟨f, hf, avoid⟩ := avoiding_game μ hμ
  have pos (j : ℕ) (hj : j < 2) (σ : List ℕ → ℕ) :
      ∃ B ⊆ f '' {z : Space | Follows j σ z}, MeasurableSet B ∧ μ B ≠ 0 := by
    let A := f '' {z : Space | Follows j σ z}
    have hA := analytic_nullMeasurable ((follows_borel j σ).analyticSet_image hf) μ
    obtain ⟨B, hB, hm, he⟩ := hA.exists_measurable_subset_ae_eq
    refine ⟨B, hB, hm, ?_⟩
    rw [measure_congr he]
    intro hnull
    have hlt : μ A < μ univ / 2 := hnull.trans_lt (ENNReal.div_pos hμ (by simp))
    obtain ⟨U, hAU, hU, hsmall⟩ := A.exists_isOpen_lt_of_lt _ hlt
    let τ := fun p : List ℕ => nameOpen U (p.length / 2)
    rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl
    · exact avoid 1 (by decide) U hU hsmall _ (followsII_play σ τ)
        (hAU ⟨_, followsI_play σ τ, rfl⟩)
    · exact avoid 0 (by decide) U hU hsmall _ (followsI_play τ σ)
        (hAU ⟨_, followsII_play τ σ, rfl⟩)
  rcases hd f hf with ⟨σ, hσ⟩ | ⟨τ, hτ⟩
  · obtain ⟨B, hB, hm, hn⟩ := pos 0 (by decide) σ
    exact ⟨B, hm, hn, Or.inl (hB.trans (image_subset_iff.mpr hσ))⟩
  · obtain ⟨B, hB, hm, hn⟩ := pos 1 (by decide) τ
    exact ⟨B, hm, hn, Or.inr (hB.trans (image_subset_iff.mpr hτ))⟩

-- The overlap of the measurable hulls of the two sides is the only possible obstruction.
-- Its restriction gives zero mass to every measurable set contained in either side.
private lemma regularity_finite {S : Set Space} (μ : Measure Space) [IsFiniteMeasure μ]
    (hd : ∀ f : Space → Space, Measurable f → Determined (f ⁻¹' S)) : NullMeasurableSet S μ := by
  let G := toMeasurable μ S ∩ toMeasurable μ Sᶜ
  suffices h : μ G = 0 by
    refine (measurableSet_toMeasurable μ S).nullMeasurableSet.congr (ae_eq_set.mpr ⟨?_, ?_⟩)
    · apply measure_mono_null _ h
      exact fun x hx => ⟨hx.1, subset_toMeasurable μ Sᶜ hx.2⟩
    · simp [sdiff_eq_empty.mpr (subset_toMeasurable μ S)]
  by_contra h
  obtain ⟨B, hm, hn, hB⟩ :=
    positive_outcomes (μ.restrict G) (by rwa [Measure.restrict_apply_univ]) hd
  rw [Measure.restrict_apply hm] at hn
  have disj {A : Set Space} (hdj : Disjoint A B) : μ (toMeasurable μ A ∩ B) = 0 := by
    rw [Measure.measure_toMeasurable_inter hm (measure_ne_top _ _), hdj.inter_eq, measure_empty]
  apply hn
  rcases hB with hs | hs
  · apply measure_mono_null _ (disj (disjoint_compl_left.mono_right hs))
    exact fun x hx => ⟨hx.2.2, hx.1⟩
  · apply measure_mono_null _ (disj (disjoint_compl_right.mono_right hs))
    exact fun x hx => ⟨hx.2.1, hx.1⟩

/-- **Measurability from determinacy.** Let `Γ` be a family of subsets of Baire space `ℕ^ℕ`,
closed under preimages by Borel maps `ℕ^ℕ → ℕ^ℕ`, all of whose members are determined. Then every
member of `Γ` is `μ`-measurable for every σ-finite Borel measure `μ` on `ℕ^ℕ`
(J. Mycielski and S. Świerczkowski, *On the Lebesgue measurability and the axiom of
determinateness*, Fund. Math. 54 (1964) 67–71; Moschovakis, *Descriptive Set Theory*, 2nd ed.,
AMS 2009, 6A.17–6A.18, with Harrington's covering game). -/
public theorem nullMeasurableSet_of_determined {Γ : Set (Set (ℕ → ℕ))}
    (hΓ : ∀ f : (ℕ → ℕ) → ℕ → ℕ, Measurable f → ∀ B ∈ Γ, f ⁻¹' B ∈ Γ)
    (hdet : ∀ B ∈ Γ, Determined B) {S : Set (ℕ → ℕ)} (hS : S ∈ Γ)
    (μ : Measure (ℕ → ℕ)) [SigmaFinite μ] : NullMeasurableSet S μ := by
  obtain ⟨ν, _, hμν, _⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
  exact (regularity_finite ν (fun f hf => hdet _ (hΓ f hf S hS))).mono_ac hμν

end MathlibExt.SetTheory.DeterminacyWanted
