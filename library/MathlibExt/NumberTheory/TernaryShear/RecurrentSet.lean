/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.TernaryShear.ClosedGap

/-!
# Minimal sets and late returns

In a closed invariant set admitting compact representatives, each orbit
closure contains a minimal set. In the minimal set every point returns to
each neighborhood at arbitrarily large positive times, allowing a change
of integral basis.
-/

@[expose] public noncomputable section

open Matrix Set Filter Topology
open scoped Matrix.Norms.Elementwise

namespace MathlibExt.NumberTheory.TernaryShear

private local instance instFirstCountableTopologyMat : FirstCountableTopology Mat :=
  inferInstanceAs (FirstCountableTopology (Fin 3 → Fin 3 → ℝ))

/-- The orbit of a frame under the two commuting actions. -/
def orbit (x : Mat) : Set Mat := {z | ∃ t γ, move t γ x = z}

/-- A nonempty closed invariant set in which every orbit is dense. -/
structure MinimalSet (Z : Set Mat) : Prop where
  nonempty : Z.Nonempty
  closed : IsClosed Z
  stable : Stable Z
  dense : ∀ ⦃z⦄, z ∈ Z → Z ⊆ closure (orbit z)

variable {X K Z : Set Mat} {x y : Mat}

private theorem mem_orbit (x : Mat) : x ∈ orbit x := ⟨0, 1, move_id x⟩

/-- If a closed set is stable under real shears and integral changes of basis, it contains the
closure of the orbit of each of its members. -/
theorem Stable.orbit_closure (hs : Stable X) (hc : IsClosed X) (hx : x ∈ X) :
    closure (orbit x) ⊆ X := by
  apply closure_minimal _ hc
  rintro _ ⟨t, γ, rfl⟩
  exact hs hx t γ

private theorem stable_orbit_closure (x : Mat) : Stable (closure (orbit x)) := by
  intro y hy s η
  have h : MapsTo (move s η) (orbit x) (orbit x) := by
    rintro _ ⟨t, γ, rfl⟩
    exact ⟨s + t, γ * η, (move_move s t γ η x).symm⟩
  exact h.closure (continuous_move s η) hy

/-- If `x` belongs to a stable set, then so does `x * basis γ` for every integral change of
basis `γ`. -/
theorem Stable.change (hs : Stable X) (hx : x ∈ X) (γ : Change) : x * basis γ ∈ X := by
  simpa [move] using hs hx 0 γ

private theorem meet_chain (hk : IsCompact K) (hr : Represents K X)
    {c : Set (Set Mat)} (hc : IsChain (· ⊆ ·) c) (hn : c.Nonempty)
    (h : ∀ Y ∈ c, Y ⊆ X ∧ Y.Nonempty ∧ IsClosed Y ∧ Stable Y) :
    (⋂ Y : c, Y.val).Nonempty := by
  let := hn.to_subtype
  have hd : Directed (· ⊇ ·) (fun Y : c => K ∩ Y.val) := by
    intro A B
    rcases hc.total A.property B.property with hab | hba
    · exact ⟨A, Subset.rfl, inter_subset_inter_right _ hab⟩
    · exact ⟨B, inter_subset_inter_right _ hba, Subset.rfl⟩
  have hne (Y : c) : (K ∩ Y.val).Nonempty := by
    obtain ⟨hY, ⟨y, hy⟩, _, hs⟩ := h Y Y.property
    obtain ⟨γ, hγ⟩ := hr (hY hy)
    exact ⟨_, hγ, hs.change hy γ⟩
  have hco (Y : c) : IsCompact (K ∩ Y.val) :=
    hk.inter_right (h Y Y.property).2.2.1
  obtain ⟨z, hz⟩ := IsCompact.nonempty_iInter_of_directed_nonempty_isCompact_isClosed
    _ hd hne hco fun Y => (hco Y).isClosed
  exact ⟨z, mem_iInter.mpr fun Y => (mem_iInter.mp hz Y).2⟩

/-- With compact representatives for a closed stable set, apply
`zorn_superset_nonempty` to find a minimal set inside any orbit closure there. -/
theorem minimal_exists (hk : IsCompact K) (hr : Represents K X)
    (hc : IsClosed X) (hs : Stable X) (hx : x ∈ X) :
    ∃ Z, Z ⊆ closure (orbit x) ∧ MinimalSet Z := by
  let S : Set (Set Mat) := {Y | Y ⊆ X ∧ Y.Nonempty ∧ IsClosed Y ∧ Stable Y}
  have horb {z} (hz : z ∈ X) : closure (orbit z) ∈ S :=
    ⟨hs.orbit_closure hc hz, ⟨z, subset_closure (mem_orbit z)⟩, isClosed_closure,
      stable_orbit_closure z⟩
  have hchain : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty →
      ∃ Y ∈ S, ∀ A ∈ c, Y ⊆ A := by
    intro c h ch ne
    have sub (A) (ha : A ∈ c) : (⋂ Y : c, Y.val) ⊆ A :=
      iInter_subset (fun Y : c => Y.val) ⟨A, ha⟩
    obtain ⟨B, hb⟩ := ne
    refine ⟨_, ⟨(sub B hb).trans (h hb).1, meet_chain hk hr ch ⟨B, hb⟩ (fun _ hy => h hy),
      isClosed_iInter fun A => (h A.property).2.2.1, ?_⟩, sub⟩
    intro z hz t γ
    exact mem_iInter.mpr fun A => (h A.property).2.2.2 (mem_iInter.mp hz A) t γ
  obtain ⟨Z, hz, hm⟩ := zorn_superset_nonempty S hchain _ (horb hx)
  obtain ⟨hzx, hn, hcl, hst⟩ := hm.1
  exact ⟨Z, hz, hn, hcl, hst, fun _ hy =>
    hm.2 (horb (hzx hy)) (hst.orbit_closure hcl hy)⟩

/-- For a member of a minimal set with compact representatives, any sequence
of shears admits integral adjustments with a subsequence converging in the set. -/
theorem MinimalSet.subseq (hm : MinimalSet Z) (hy : y ∈ Z) (hk : IsCompact K)
    (hr : Represents K Z) (t : ℕ → ℝ) :
    ∃ (γ : ℕ → Change) (z : Mat), z ∈ Z ∧ ∃ φ : ℕ → ℕ,
      StrictMono φ ∧ Tendsto (fun i => move (t (φ i)) (γ (φ i)) y) atTop (𝓝 z) := by
  have h (n) : ∃ γ, move (t n) γ y ∈ K := by
    have ht : U (t n) * y ∈ Z := by simpa [move] using hm.stable hy (t n) 1
    exact hr ht
  choose γ hγ using h
  obtain ⟨z, _, φ, hφ, hz⟩ := hk.tendsto_subseq hγ
  exact ⟨γ, z, hm.closed.mem_of_tendsto hz (.of_forall fun i => hm.stable hy _ _), φ, hφ, hz⟩

/-- Each member of a minimal set with compact representatives returns, up to
integral basis change, to any of its neighborhoods after any time bound. -/
theorem MinimalSet.late (hm : MinimalSet Z) (hy : y ∈ Z) (hk : IsCompact K)
    (hr : Represents K Z) {N : Set Mat} (hN : IsOpen N) (hyn : y ∈ N) (R : ℝ) :
    ∃ t > R, ∃ γ, move t γ y ∈ N := by
  obtain ⟨γ, z, hz, φ, hφ, ht⟩ := hm.subseq hy hk hr Nat.cast
  obtain ⟨_, hn, s, η, rfl⟩ := mem_closure_iff_nhds.mp (hm.dense hz hy) N (hN.mem_nhds hyn)
  have h1 := ((continuous_move s η).tendsto z |>.comp ht).eventually (hN.mem_nhds hn)
  have h2 : Tendsto (fun i => (φ i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hφ.tendsto_atTop
  obtain ⟨i, hi, hi'⟩ := (h1.and (h2.eventually (eventually_gt_atTop (R - s)))).exists
  exact ⟨s + φ i, by linarith, γ (φ i) * η, by rw [← move_move]; exact hi⟩

end MathlibExt.NumberTheory.TernaryShear
