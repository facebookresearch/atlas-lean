/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.LocallyFiniteSeries.MarkedWreath
import MathlibExt.GroupTheory.FiniteCompositionSeries
import Mathlib.GroupTheory.SpecificGroups.Alternating.Simple

/-!
# Extending finite composition series in both directions

Keep the old indices fixed. Below the pullback of the old series put a composition
series of the projection kernel. Above it put the two simple steps of the marked
extension. Constant tails allow the resulting series to be compared pointwise.
-/

namespace LocallyFiniteSeries

variable {E F : Type} [Group E] [Group F]

private theorem SimpleStep.pullback {A B : Subgroup E} (h : SimpleStep A B)
    {C D : Subgroup F} (hle : C ≤ D) (f : D →* B) (hf : Function.Surjective f)
    (hm : ∀ x : D, x.val ∈ C ↔ (f x).val ∈ A) : SimpleStep C D := by
  obtain ⟨_, hn, hs⟩ := h
  refine SimpleStep.of_ker hle ((QuotientGroup.mk' (A.subgroupOf B)).comp f)
    ((QuotientGroup.mk'_surjective _).comp hf) ?_
  ext x
  rw [MonoidHom.mem_ker, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
    QuotientGroup.eq_one_iff]
  exact hm x

private theorem SimpleStep.map {A B : Subgroup E} (h : SimpleStep A B)
    (f : E →* F) (hf : Function.Injective f) : SimpleStep (A.map f) (B.map f) := by
  let e := B.equivMapOfInjective f hf
  refine h.pullback (Subgroup.map_mono h.1) e.symm.toMonoidHom e.symm.surjective ?_
  intro y
  obtain ⟨x, rfl⟩ := e.surjective y
  change (f x.val ∈ A.map f ↔ (e.symm (e x)).val ∈ A)
  rw [e.symm_apply_apply, Subgroup.mem_map_iff_mem hf]

private theorem SimpleStep.comap {A B : Subgroup E} (h : SimpleStep A B)
    (f : F →* E) (hf : Function.Surjective f) : SimpleStep (A.comap f) (B.comap f) :=
  h.pullback (Subgroup.comap_mono h.1) (f.subgroupComap B)
    (f.subgroupComap_surjective B hf) (fun _ ↦ Iff.rfl)

/-- An integer-indexed finite series: constant at the endpoints outside a bounded
interval containing zero, with normal, simple factors wherever consecutive levels differ. -/
@[expose] public def BoundedSeries (H : ℤ → Subgroup E) : Prop :=
  (∃ l ≤ (0 : ℤ), H l = ⊥) ∧ (∃ u ≥ (0 : ℤ), H u = ⊤) ∧
    ∀ k, H k = H (k + 1) ∨ SimpleStep (H k) (H (k + 1))

/-- The levels of a bounded series are monotone, by `monotone_int_of_le_succ`. -/
public theorem BoundedSeries.monotone {H : ℤ → Subgroup E} (h : BoundedSeries H) :
    Monotone H :=
  monotone_int_of_le_succ fun k ↦ (h.2.2 k).elim le_of_eq And.left

private theorem finite_series (E : Type) [Group E] [Finite E] :
    ∃ H : ℤ → Subgroup E, BoundedSeries H ∧ H 0 = ⊤ := by
  obtain ⟨n, s, hs, ht, hstep⟩ := Subgroup.exists_composition_series E
  let i (k : ℤ) : Fin (n + 1) := ⟨min (k + n).toNat n, by omega⟩
  have h0 : i (-n) = 0 := by ext; simp [i]
  have hn : i 0 = Fin.last n := by ext; simp [i]
  have hlast := (congrArg s hn).trans ht
  refine ⟨fun k ↦ s (i k), ⟨⟨-n, by omega, (congrArg s h0).trans hs⟩,
    ⟨0, le_rfl, hlast⟩, ?_⟩, hlast⟩
  intro k
  dsimp only
  by_cases he : i k = i (k + 1)
  · exact Or.inl (congrArg s he)
  right
  have hne : (i k).val ≠ (i (k + 1)).val := fun h ↦ he (Fin.ext h)
  have hlt : (i k).val < n := by dsimp [i] at *; omega
  let j : Fin n := ⟨(i k).val, hlt⟩
  have h1 : i (k + 1) = j.succ := by
    ext
    simp only [j, Fin.val_succ, i] at *
    omega
  rw [h1]
  exact hstep j

private theorem extend_levels {H : ℤ → Subgroup E} (h : BoundedSeries H) [Finite F]
    {P B : Subgroup F} (π : P →* E) (s : E →* P) (hs : ∀ x, π (s x) = x)
    (hP : SimpleStep P B) (hB : SimpleStep B ⊤) :
    ∃ L : ℤ → Subgroup F, BoundedSeries L ∧ L 0 ≠ ⊤ ∧
      ∀ k x, (s x).val ∈ L k ↔ x ∈ H k := by
  obtain ⟨l, hl, hbot⟩ := h.1
  obtain ⟨u, hu, htop⟩ := h.2.1
  obtain ⟨K, hK, hK0⟩ := finite_series π.ker
  let ι := P.subtype.comp π.ker.subtype
  have hi : Function.Injective ι := P.subtype_injective.comp π.ker.subtype_injective
  let low (k : ℤ) := (K (k - l)).map ι
  let mid (k : ℤ) := ((H k).comap π).map P.subtype
  let L (k : ℤ) := if k < l then low k else if k ≤ u then mid k else
    if k = u + 1 then B else ⊤
  have middle (k : ℤ) (hk : l ≤ k) (hku : k ≤ u) : L k = mid k := by
    simp [L, not_lt.mpr hk, hku]
  have left (k : ℤ) (hk : k ≤ l) : L k = low k := by
    rcases hk.eq_or_lt with rfl | hlt
    · rw [middle _ le_rfl (by omega)]
      unfold mid low
      rw [sub_self, hK0, hbot, Subgroup.map_top]
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        exact ⟨⟨a, ha⟩, rfl⟩
      · rintro ⟨a, rfl⟩
        exact ⟨a.val, a.property, rfl⟩
    · simp [L, hlt]
  have atTop : L u = P := by
    rw [middle _ (by omega) le_rfl]
    simp [mid, htop, Subgroup.map_top]
  have above : L (u + 1) = B := by simp [L, show ¬ u + 1 < l by omega]
  have last (k : ℤ) (hk : u + 1 < k) : L k = ⊤ := by
    simp [L, show ¬ k < l by omega, show ¬ k ≤ u by omega, hk.ne']
  refine ⟨L, ⟨?_, ⟨u + 2, by omega, last _ (by omega)⟩, ?_⟩, ?_, ?_⟩
  · obtain ⟨a, ha, hKa⟩ := hK.1
    refine ⟨a + l, by omega, ?_⟩
    rw [left _ (by omega)]
    simp [low, hKa]
  · intro k
    by_cases hk : k < l
    · rw [left _ hk.le, left _ (by omega)]
      unfold low
      rw [show k + 1 - l = k - l + 1 by omega]
      exact (hK.2.2 (k - l)).imp (congrArg (Subgroup.map ι)) (fun e ↦ e.map ι hi)
    by_cases hku : k < u
    · rw [middle _ (by omega) hku.le, middle _ (by omega) (by omega)]
      rcases h.2.2 k with e | e
      · left; unfold mid; rw [e]
      · exact Or.inr ((e.comap π (Function.LeftInverse.surjective hs)).map _ P.subtype_injective)
    rcases eq_or_ne k u with rfl | hne
    · rw [atTop, above]
      exact Or.inr hP
    rcases eq_or_ne k (u + 1) with rfl | hne'
    · rw [above, last _ (by omega)]
      exact Or.inr hB
    rw [last _ (by omega), last _ (by omega)]
    exact Or.inl rfl
  · rw [middle 0 hl hu]
    intro he
    have hle : (⊤ : Subgroup F) ≤ B := he ▸ (Subgroup.map_subtype_le _).trans hP.1
    obtain ⟨_, hn, hsimple⟩ := hB
    exact QuotientGroup.nontrivial_iff.mp hsimple.toNontrivial (Subgroup.subgroupOf_eq_top.mpr hle)
  · intro k x
    by_cases hk : k < l
    · rw [left _ hk.le]
      constructor
      · rintro ⟨a, _, he⟩
        have he' : a.val = s x := P.subtype_injective he
        have hx : x = 1 := (hs x).symm.trans (he' ▸ a.property : π (s x) = 1)
        rw [hx]
        exact (H k).one_mem
      · intro hx
        have hx' := h.monotone hk.le hx
        rw [hbot, Subgroup.mem_bot] at hx'
        rw [hx', map_one]
        exact (low k).one_mem
    by_cases hku : k ≤ u
    · rw [middle _ (by omega) hku]
      change P.subtype (s x) ∈ ((H k).comap π).map P.subtype ↔ _
      rw [Subgroup.mem_map_iff_mem P.subtype_injective, Subgroup.mem_comap, hs]
    have hx := h.monotone (le_of_not_ge hku) (show x ∈ H u by rw [htop]; trivial)
    refine iff_of_true ?_ hx
    by_cases he : k = u + 1
    · rw [he, above]
      exact hP.1 (s x).property
    · rw [last _ (by omega)]
      trivial

/-- A finite perfect group with a bounded series. -/
public structure Stage where
  /-- The underlying type. -/
  carrier : Type
  /-- The group structure on the stage. -/
  [group : Group carrier]
  /-- The group has finite order. -/
  [finite : Finite carrier]
  /-- Every stage is perfect. -/
  [perfect : Group.IsPerfect carrier]
  /-- The subgroups at integer levels. -/
  level : ℤ → Subgroup carrier
  /-- All nonconstant steps have simple factors. -/
  series : BoundedSeries level

attribute [instance] Stage.group Stage.finite Stage.perfect

/-- A stage with nontrivial level zero exists. -/
public theorem Stage.exists_start : ∃ X : Stage, X.level 0 ≠ ⊥ := by
  let E := alternatingGroup (Fin 5)
  have : IsSimpleGroup E := alternatingGroup.isSimpleGroup (by simp)
  have : Group.IsPerfect E := ⟨commutator_alternatingGroup_eq_top (by simp)⟩
  obtain ⟨H, h, h0⟩ := finite_series E
  exact ⟨{ carrier := E, level := H, series := h }, h0.trans_ne top_ne_bot⟩

/-- Extend the stage by a map reflecting membership at every level. The new zero level
is proper, and killing one nonidentity image under a homomorphism kills the entire image. -/
public theorem Stage.extend (X : Stage) :
    ∃ (Y : Stage) (f : X.carrier →* Y.carrier), Y.level 0 ≠ ⊤ ∧
      (∀ k x, f x ∈ Y.level k ↔ x ∈ X.level k) ∧
      ∀ (D : Type) [Group D] (g : Y.carrier →* D) (x : X.carrier),
        x ≠ 1 → g (f x) = 1 → ∀ y, g (f y) = 1 := by
  obtain ⟨F, gF, hF, hp, P, B, π, s, hP, hB, hs, hg⟩ := exists_marked_extension X.carrier
  obtain ⟨L, hL, h0, hl⟩ := extend_levels X.series π s hs hP hB
  exact ⟨{ carrier := F, level := L, series := hL }, P.subtype.comp s, h0, hl, hg⟩

end LocallyFiniteSeries
