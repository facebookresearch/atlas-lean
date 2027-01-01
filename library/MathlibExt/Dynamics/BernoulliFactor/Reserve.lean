/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.ProductMeasure
public import Mathlib.Algebra.Group.Action.Pointwise.Finset
public import Mathlib.Dynamics.SymbolicDynamics.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.MeasureTheory.Measure.Real
import MathlibExt.Probability.PointProcess.BinaryCylinderLaw
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith

/-!
# Reserving bits in a binary Bernoulli shift

At a marked point a finite collection of coordinates can be changed arbitrarily without changing
any of the marks. We construct sparse marks with a lower density bound and a finite dependence
window, including for groups with elements of order two.
-/

@[expose] public section

namespace MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted

/-- The shift action of `Γ` on `Γ → A`: `(γ • x) h = x (γ⁻¹ h)`. -/
def shift {Γ A : Type*} [Group Γ] (γ : Γ) (x : Γ → A) : Γ → A :=
  fun h => x (γ⁻¹ * h)

/-- The uniform Bernoulli measure on `{0, 1}^Γ`. -/
noncomputable def twoShiftMeasure (Γ : Type*) : MeasureTheory.Measure (Γ → Fin 2) :=
  MeasureTheory.Measure.infinitePi fun _ => ProbabilityTheory.uniformOn (Set.univ : Set (Fin 2))

end MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted

namespace MathlibExt.Dynamics.BernoulliFactor

open MathlibExt.Dynamics.BernoulliShiftFactorNonamenableAMR11Problem0034Wanted
open MeasureTheory ProbabilityTheory Finset
open scoped Pointwise

variable {G J : Type} [Group G]

/-- Binary configurations indexed by a group. -/
abbrev Config (G : Type) := G → Fin 2

instance instProbabilityTwoShift : IsProbabilityMeasure (twoShiftMeasure G) := by
  unfold twoShiftMeasure
  infer_instance

/-- The binary `SymbolicDynamics.FullShift.mulShift` reads positions relative to `g`. -/
abbrev view (g : G) : Config G → Config G := SymbolicDynamics.FullShift.mulShift g

/-- `SymbolicDynamics.FullShift.mulShift_one` for binary configurations. -/
@[simp] lemma view_one (x : Config G) : view 1 x = x :=
  SymbolicDynamics.FullShift.mulShift_one x

/-- Use `SymbolicDynamics.FullShift.mulShift_mul` in reverse to combine two offsets. -/
@[simp] lemma view_view (g h : G) (x : Config G) : view h (view g x) = view (g * h) x :=
  (SymbolicDynamics.FullShift.mulShift_mul g h x).symm

/-- A binary view is measurable by `BinaryCylinderLaw.measurable_leftShift` at `g⁻¹`. -/
@[fun_prop] lemma measurable_view (g : G) : Measurable (view g) := by
  rw [← inv_inv g]
  exact BinaryCylinderLaw.measurable_leftShift (α := Fin 2) g⁻¹

lemma preserving_view (g : G) : MeasurePreserving (view g) (twoShiftMeasure G)
    (twoShiftMeasure G) :=
  ⟨measurable_view _, Measure.map_infinitePi_infinitePi_of_inj
    (P := fun _ : G => uniformOn (Set.univ : Set (Fin 2))) (mul_right_injective g)⟩

/-- Positions used by the reserved string, relative to each mark. A mark is decided by a window
and its string may be replaced without changing the mark set. -/
structure Reserve (G J : Type) [Group G] where
  event : Set (Config G)
  window : Finset G
  local_event : ∀ x y : Config G, (∀ a ∈ window, x a = y a) → (x ∈ event ↔ y ∈ event)
  pos : J ↪ G
  separate : ∀ (x : Config G) (g h : G), view g x ∈ event → view h x ∈ event →
    ∀ i j, g * pos i = h * pos j → g = h
  stable : ∀ (x y : Config G) (g : G), view g x ∈ event →
    (∀ a, (∀ i, a ≠ g * pos i) → x a = y a) → ∀ h, (view h x ∈ event ↔ view h y ∈ event)

omit [Group G] in
private lemma local_preimage (E : Set (Config G)) (F : Finset G)
    (h : ∀ x y : Config G, (∀ a ∈ F, x a = y a) → (x ∈ E ↔ y ∈ E)) :
    ∃ A : Set (F → Fin 2), MeasurableSet A ∧ E = F.restrict ⁻¹' A := by
  refine ⟨F.restrict '' E, (Set.toFinite _).measurableSet, ?_⟩
  ext x
  constructor
  · exact fun hx => ⟨x, hx, rfl⟩
  · rintro ⟨y, hy, he⟩
    exact (h y x (fun a ha => congrFun he ⟨a, ha⟩)).mp hy

lemma Reserve.measurable_event (R : Reserve G J) : MeasurableSet R.event := by
  obtain ⟨A, hA, he⟩ := local_preimage _ _ R.local_event
  rw [he]
  exact hA.preimage (Measurable.of_eval fun i => measurable_pi_apply i.val)

open Classical in
lemma Reserve.independent (R : Reserve G J) (g : G)
    (hd : Disjoint R.window (g • R.window)) :
    (twoShiftMeasure G).real (R.event ∩ view g ⁻¹' R.event) =
      (twoShiftMeasure G).real R.event ^ 2 := by
  obtain ⟨A, hA, he⟩ := local_preimage _ _ R.local_event
  obtain ⟨B, hB, hf⟩ := local_preimage (view g ⁻¹' R.event) (g • R.window)
    (fun x y h => R.local_event _ _ fun a ha => h _ ((mul_mem_smul_finset_iff g).mpr ha))
  have hi : iIndepFun (fun i (x : Config G) => x i) (twoShiftMeasure G) :=
    iIndepFun_infinitePi (P := fun _ : G => uniformOn (Set.univ : Set (Fin 2)))
      (X := fun _ x => x) (fun _ => measurable_id)
  have hInd := hi.indepFun_finset _ _ hd (fun i => measurable_pi_apply i)
  have hh := hInd.measure_inter_preimage_eq_mul A B hA hB
  change twoShiftMeasure G (R.window.restrict ⁻¹' A ∩ (g • R.window).restrict ⁻¹' B) =
    twoShiftMeasure G (R.window.restrict ⁻¹' A) *
      twoShiftMeasure G ((g • R.window).restrict ⁻¹' B) at hh
  rw [← he, ← hf, (preserving_view g).measure_preimage R.measurable_event.nullMeasurableSet] at hh
  rw [Measure.real, hh, ENNReal.toReal_mul, sq]; rfl

section Windows

variable [DecidableEq G]

private lemma overlap {g h a : G} {F : Finset G} (hg : a ∈ g • F) (hh : a ∈ h • F) :
    g⁻¹ * h ∈ F * F⁻¹ := by
  have hb := mul_mem_mul (inv_smul_mem_iff.mpr hg) (inv_mem_inv (inv_smul_mem_iff.mpr hh))
  simpa [smul_eq_mul, mul_assoc] using hb

private lemma thin_set [Infinite G] (n : ℕ) :
    ∃ U : Finset G, U.card = n ∧ ∀ g : G, g ≠ 1 → (U ∩ g • U).card ≤ 2 := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨U, hu, ht⟩ := ih
    let D := U * U⁻¹
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (U ∪ D * U)
    have ha' := not_or.mp (mt mem_union.mpr ha)
    refine ⟨insert a U, by rw [card_insert_of_notMem ha'.1, hu], fun g hg => ?_⟩
    rw [smul_finset_insert, smul_eq_mul]
    by_cases hd : g ∈ D
    · have h₁ : a ∉ g • U := fun h => ha'.2 (by
        obtain ⟨y, hy, rfl⟩ := mem_smul_finset.mp h
        exact mul_mem_mul hd hy)
      have h₂ : g * a ∉ U := by
        intro h
        have hgi : g⁻¹ ∈ D := by simpa [D, mul_inv_rev] using (show g⁻¹ ∈ D⁻¹ from
          mem_inv.mpr ⟨_, hd, rfl⟩)
        exact ha'.2 (by simpa using mul_mem_mul hgi h)
      have h₃ : a ≠ g * a := fun he => hg (mul_right_cancel (he.symm.trans (one_mul _).symm))
      refine (card_le_card ?_).trans (ht g hg)
      intro b hb
      simp only [mem_inter, mem_insert] at hb ⊢
      rcases hb with ⟨rfl | hb, hb'⟩
      · exact False.elim (hb'.elim h₃ h₁)
      · exact ⟨hb, hb'.resolve_left (fun h => h₂ (h ▸ hb))⟩
    · have hsub : insert a U ∩ insert (g * a) (g • U) ⊆ {a, g * a} := by
        intro b hb
        simp only [mem_inter, mem_insert, mem_singleton] at hb ⊢
        by_contra! h
        have hm := overlap (g := 1) (by simpa using hb.1.resolve_left h.1)
          (hb.2.resolve_left h.2)
        exact hd (by simpa using hm)
      exact (card_le_card hsub).trans card_le_two

private def raw (A : Finset G) (x : Config G) (g : G) : Prop := ∀ a ∈ A, x (g * a) = 1

private def protectedEvent (A U D : Finset G) : Set (Config G) :=
  {x | raw A x 1 ∧ (∀ d ∈ D * D, d ≠ 1 → ¬ raw A x d) ∧
    ∀ d ∈ D, d ≠ 1 → ∃ a ∈ A, d * a ∉ U ∧ x (d * a) ≠ 1}

private lemma at_site {g : G} {A U D : Finset G} {x : Config G} :
    view g x ∈ protectedEvent A U D ↔ raw A x g ∧
      (∀ h, g⁻¹ * h ∈ D * D → h ≠ g → ¬ raw A x h) ∧
      ∀ h, g⁻¹ * h ∈ D → h ≠ g → ∃ a ∈ A, h * a ∉ g • U ∧ x (h * a) ≠ 1 := by
  simp only [protectedEvent, Set.mem_ofPred_eq, raw, view, one_mul]
  refine and_congr_right fun _ => and_congr ?_ ?_
  · constructor
    · intro H h hh hne
      simpa [mul_assoc] using H _ hh (by simpa [inv_mul_eq_one, eq_comm] using hne)
    · intro H d hd hne
      simpa [mul_assoc] using H (g * d) (by simpa using hd) (by simpa using hne)
  · constructor
    · intro H h hh hne
      simpa [← inv_smul_mem_iff, smul_eq_mul, mul_assoc] using
        H _ hh (by simpa [inv_mul_eq_one, eq_comm] using hne)
    · intro H d hd hne
      simpa [← inv_smul_mem_iff, smul_eq_mul, mul_assoc] using
        H (g * d) (by simpa using hd) (by simpa using hne)

private lemma stable_event {A U : Finset G} (hA : A ⊆ U) {x y : Config G} {g : G}
    (hm : view g x ∈ protectedEvent A U (U * U⁻¹))
    (hxy : ∀ a, a ∉ g • U ∨ a ∈ g • A → x a = y a) (h : G) :
    view h x ∈ protectedEvent A U (U * U⁻¹) ↔ view h y ∈ protectedEvent A U (U * U⁻¹) := by
  let D := U * U⁻¹
  obtain ⟨hraw, hfar, hguard⟩ := at_site.mp hm
  have ov (k a : G) (ha : a ∈ A) (hg : k * a ∈ g • U) : g⁻¹ * k ∈ D :=
    overlap hg ((mul_mem_smul_finset_iff k).mpr (hA ha))
  have fixedRaw (k : G) : raw A x k ↔ raw A y k := by
    by_cases hkg : k = g
    · subst k
      exact forall_congr' fun a => forall_congr' fun ha => by
        rw [hxy _ (.inr ((mul_mem_smul_finset_iff _).mpr ha))]
    by_cases hd : g⁻¹ * k ∈ D
    · obtain ⟨a, ha, hga, hz⟩ := hguard k hd hkg
      exact iff_of_false (fun hr => hz (hr a ha))
        (fun hr => hz ((hxy _ (.inl hga)).trans (hr a ha)))
    · exact forall_congr' fun a => forall_congr' fun ha => by
        rw [hxy _ (.inl (mt (ov _ _ ha) hd))]
  rw [at_site, at_site]
  simp_rw [← fixedRaw]
  refine and_congr_right fun hr => and_congr_right fun _ => ?_
  refine forall_congr' fun k => forall_congr' fun hk => forall_congr' fun _ => ?_
  refine exists_congr fun a => and_congr_right fun ha => and_congr_right fun hka => ?_
  have hn : k * a ∉ g • U := by
    intro hga
    by_cases hh : h = g
    · exact hka (hh.symm ▸ hga)
    have hd : k⁻¹ * h ∈ D := by
      simpa [D, mul_inv_rev] using (show (h⁻¹ * k)⁻¹ ∈ D⁻¹ from inv_mem_inv hk)
    exact hfar h (by simpa [D, mul_assoc] using mul_mem_mul (ov k a ha hga) hd) hh hr
  rw [hxy _ (.inl hn)]

omit [Group G] [DecidableEq G] in
private lemma ones_mass (F : Finset G) :
    (twoShiftMeasure G).real {x | ∀ a ∈ F, x a = 1} = (1 / 2 : ℝ) ^ F.card := by
  change (Measure.infinitePi (fun _ : G => uniformOn (Set.univ : Set (Fin 2))
    ) ((F : Set G).pi fun _ => {(1 : Fin 2)})).toReal = _
  rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_singleton _)]
  simp [uniformOn_univ]

private lemma density {A U : Finset G} (hA : A ⊆ U) (hu : U.Nonempty)
    (ht : ∀ g : G, g ≠ 1 → (U ∩ g • U).card ≤ 2) :
    let p := (1 / 2 : ℝ) ^ A.card
    let q := (twoShiftMeasure G).real (protectedEvent A U (U * U⁻¹))
    p - U.card ^ 4 * (4 * p ^ 2) ≤ q ∧ q ≤ p := by
  let D := U * U⁻¹
  let F (d : G) := A ∪ (d • A \ U)
  let B (d : G) := {x : Config G | ∀ a ∈ F d, x a = 1}
  have h1 : (1 : G) ∈ D := by
    obtain ⟨a, ha⟩ := hu
    simpa using mul_mem_mul ha (inv_mem_inv ha)
  have ha : {x : Config G | ∀ a ∈ A, x a = 1} = {x | raw A x 1} := by simp [raw]
  have hmass := ones_mass A
  rw [ha] at hmass
  refine ⟨?_, (measureReal_mono (show protectedEvent A U D ⊆ {x | raw A x 1} from
    fun _ hx => hx.1)).trans_eq hmass⟩
  let S := (D * D).erase 1
  have hsub : {x | raw A x 1} ⊆ protectedEvent A U D ∪ ⋃ d ∈ S, B d := by
    intro x hx
    by_cases h : x ∈ ⋃ d ∈ S, B d
    · exact .inr h
    have hz (d : G) (hd : d ∈ D * D) (hne : d ≠ 1) :
        ∃ a ∈ A, d * a ∉ U ∧ x (d * a) ≠ 1 := by
      by_contra! hb
      apply h
      refine Set.mem_biUnion (mem_erase.mpr ⟨hne, hd⟩) ?_
      intro z hz
      rcases mem_union.mp hz with hh | hh
      · simpa using hx z hh
      obtain ⟨hm, hn⟩ := mem_sdiff.mp hh
      obtain ⟨a, ha', rfl⟩ := mem_smul_finset.mp hm
      exact hb a ha' hn
    refine .inl ⟨hx, ?_, fun d hd => hz d (by simpa using mul_mem_mul hd h1)⟩
    intro d hd hne hr
    obtain ⟨a, ha', _, hh⟩ := hz d hd hne
    exact hh (hr _ ha')
  have hb (d : G) (hd : d ∈ S) :
      (twoShiftMeasure G).real (B d) ≤ 4 * ((1 / 2 : ℝ) ^ A.card) ^ 2 := by
    have hle : (d • A ∩ U).card ≤ 2 := by
      rw [inter_comm]
      apply le_trans _ (ht d (mem_erase.mp hd).1)
      exact card_le_card (inter_subset_inter (Subset.refl _) (by
        intro z hz; exact inv_smul_mem_iff.mp (hA (inv_smul_mem_iff.mpr hz))))
    have hc : 2 * A.card ≤ (F d).card + 2 := by
      have hh := card_inter_add_card_sdiff (d • A) U
      rw [card_smul_finset] at hh
      have hdis : Disjoint A (d • A \ U) := disjoint_left.mpr fun _ ha' hn =>
        (mem_sdiff.mp hn).2 (hA ha')
      rw [show F d = _ from rfl, card_union_of_disjoint hdis]
      omega
    unfold B
    rw [ones_mass, ← pow_mul, mul_comm A.card]
    have he := pow_le_pow_of_le_one (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num) hc
    rw [pow_add] at he
    linarith
  have hcard : (S.card : ℝ) ≤ (U.card : ℝ) ^ 4 := by
    have hh : D.card ≤ U.card * U.card := card_mul_le.trans (by rw [card_inv])
    have he := (show S.card ≤ (D * D).card from card_erase_le).trans
      (card_mul_le.trans (Nat.mul_le_mul hh hh))
    exact_mod_cast he.trans_eq (by ring : U.card * U.card * (U.card * U.card) = U.card ^ 4)
  have hle := (measureReal_mono (μ := twoShiftMeasure G) hsub).trans (measureReal_union_le _ _)
  have hbound := (measureReal_biUnion_finset_le (μ := twoShiftMeasure G) S B).trans (sum_le_sum hb)
  rw [sum_const, nsmul_eq_mul] at hbound
  apply sub_le_iff_le_add.mpr
  exact hmass.ge.trans (hle.trans (add_le_add le_rfl
    (hbound.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))))

end Windows

/-- Reserve a string indexed by `J` at isolated marks, initially selected by `r` guard bits.
The probability lost to isolation is at most four times the fourth power of the block size
multiplied by the square of the initial probability. -/
lemma exists_reserve (G J : Type) [Group G] [Infinite G] [Fintype J] (r : ℕ) (hr : 0 < r) :
    ∃ R : Reserve G J, let n := r + Fintype.card J
      let p := (1 / 2 : ℝ) ^ r
      R.window.card ≤ n ^ 5 ∧ p - (n : ℝ) ^ 4 * (4 * p ^ 2) ≤ (twoShiftMeasure G).real R.event ∧
        (twoShiftMeasure G).real R.event ≤ p := by
  classical
  obtain ⟨U, hu, ht⟩ := thin_set (G := G) (r + Fintype.card J)
  obtain ⟨A, ha, hr'⟩ := exists_subset_card_eq (show r ≤ U.card by omega)
  have hn : U.Nonempty := card_pos.mp (by omega)
  obtain ⟨a, h⟩ := hn
  let D := U * U⁻¹
  have hone : (1 : G) ∈ D := by simpa using mul_mem_mul h (inv_mem_inv h)
  have hcard : Fintype.card J = Fintype.card ↥(U \ A) := by
    rw [Fintype.card_coe, card_sdiff_of_subset ha]; omega
  let e := Fintype.equivOfCardEq hcard
  let pos : J ↪ G := e.toEmbedding.trans (Function.Embedding.subtype _)
  have hp (i : J) : pos i ∈ U ∧ pos i ∉ A := mem_sdiff.mp (e i).property
  have hloc (x y : Config G) (hxy : ∀ z ∈ D * D * A, x z = y z) :
      x ∈ protectedEvent A U D ↔ y ∈ protectedEvent A U D := by
    have hh (d : G) (hd : d ∈ D * D) : raw A x d ↔ raw A y d :=
      forall_congr' fun b => forall_congr' fun hb => by rw [hxy _ (mul_mem_mul hd hb)]
    have hh' (d : G) (hd : d ∈ D) : d ∈ D * D := by simpa using mul_mem_mul hd hone
    refine and_congr (hh 1 (hh' _ hone)) (and_congr ?_ ?_)
    · exact forall_congr' fun d => forall_congr' fun hd => imp_congr_right fun _ =>
        not_congr (hh d hd)
    · exact forall_congr' fun d => forall_congr' fun hd => imp_congr_right fun _ =>
        exists_congr fun b => and_congr_right fun hb => by rw [hxy _ (mul_mem_mul (hh' d hd) hb)]
  have hsep (x : Config G) (g k : G) (hg : view g x ∈ protectedEvent A U D)
      (hk : view k x ∈ protectedEvent A U D) (i j : J) (he : g * pos i = k * pos j) : g = k := by
    have hd : g⁻¹ * k ∈ D := overlap ((mul_mem_smul_finset_iff g).mpr (hp i).1)
      (by rw [he]; exact (mul_mem_smul_finset_iff k).mpr (hp j).1)
    exact by_contra fun hne => (at_site.mp hg).2.1 k (by simpa using mul_mem_mul hd hone)
      (Ne.symm hne) (at_site.mp hk).1
  have hstable (x y : Config G) (g : G) (hg : view g x ∈ protectedEvent A U D)
      (hxy : ∀ a, (∀ i, a ≠ g * pos i) → x a = y a) (k : G) :
      view k x ∈ protectedEvent A U D ↔ view k y ∈ protectedEvent A U D := by
    refine stable_event ha hg (fun z hz => hxy z fun i he => ?_) k
    subst z
    exact hz.elim (fun h' => h' ((mul_mem_smul_finset_iff g).mpr (hp i).1))
      (fun h' => (hp i).2 ((mul_mem_smul_finset_iff g).mp h'))
  refine ⟨⟨protectedEvent A U D, D * D * A, hloc, pos, hsep, hstable⟩, ?_, ?_⟩
  · have hd : D.card ≤ U.card * U.card := card_mul_le.trans (by rw [card_inv])
    have hd' := card_mul_le.trans (Nat.mul_le_mul hd hd)
    exact card_mul_le.trans ((Nat.mul_le_mul hd' (card_le_card ha)).trans_eq (by rw [hu]; ring))
  · simpa only [hu, hr', Nat.cast_add, D] using density ha ⟨a, h⟩ ht

end MathlibExt.Dynamics.BernoulliFactor
