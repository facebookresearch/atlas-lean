/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Rotation
public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Length
public import Mathlib.GroupTheory.GroupAction.Quotient
public import Mathlib.Algebra.Group.Action.Sum
public import Mathlib.Topology.EMetricSpace.Diam
public import MathlibExt.GroupTheory.ProjectionComplex.Reconstruction

/-!
# A Greendlinger lemma for the normal closure of a small cancellation subgroup

Let `E` be a subgroup of a group `G` with a word length, `B` a subset of `G` with `E * B = B`, and
`R₀` a normal subgroup of `E`. The structure `SC` collects small cancellation conditions with
constants `C` and `L`: nearest-point projection to `B` has the property `Len.PR B C`; a translate
`g * B` with `g ∉ E` has a projection to `B` of diameter at most `C`; a nontrivial element of `R₀`
moves every point of `B` by at least `L`; and every ball meets finitely many translates of `B`.

The translates of `B`, indexed by `G ⧸ E`, together with the points of `G` form a projection
system, on which the conjugates of `R₀` act as rotations. The library theorem
`ProjectionComplex.exists_strongProjectionDistances_of_projectionAxioms` changes its distances by a
bounded amount so that the strong axioms hold. With the Greendlinger lemma for rotations this gives
`SC.gl`: when `L` is large compared with `C`, every nontrivial element `n` of the normal closure of
`R₀` and every `u` have a translate of `B` to which `u` and `n * u` have projections at distance at
least `L - 200 * (C + 1)`.
-/

@[expose] public section

open scoped ENNReal NNReal

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

/-- Small cancellation conditions with constants `C`, `L` for a set `B` and subgroups `R₀ ≤ E`. -/
structure SC (ℓ : Len G) (E R₀ : Subgroup G) (B : Set G) (C L : ℕ) : Prop where
  /-- The set `B` is nonempty. -/
  ne : B.Nonempty
  /-- The subgroup `E` preserves `B`. -/
  inv : ∀ e ∈ E, ∀ b ∈ B, e * b ∈ B
  /-- Nearest-point projection to `B` has the property `Len.PR`. -/
  pr : ℓ.PR B C
  /-- A translate of `B` by an element outside `E` has a small projection to `B`. -/
  small : ∀ g ∉ E, ∀ b ∈ B, ∀ b' ∈ B, ∀ p q, ℓ.Near B (g * b) p → ℓ.Near B (g * b') q →
    ℓ.D p q ≤ C
  /-- The subgroup `R₀` is contained in `E`. -/
  le : R₀ ≤ E
  /-- The subgroup `E` normalises `R₀`. -/
  nor : ∀ e ∈ E, ∀ ρ ∈ R₀, e * ρ * e⁻¹ ∈ R₀
  /-- A nontrivial element of `R₀` moves every point of `B` by at least `L`. -/
  far : ∀ ρ ∈ R₀, ρ ≠ 1 → ∀ b ∈ B, L ≤ ℓ.D b (ρ * b)
  /-- Every ball meets only finitely many translates of `B`. -/
  fin : ∀ u n, {a : G ⧸ E | ∃ g b : G, (g : G ⧸ E) = a ∧ b ∈ B ∧ ℓ.D u (g * b) ≤ n}.Finite

namespace SC

variable {ℓ : Len G} {E R₀ : Subgroup G} {B : Set G} {C L : ℕ}

/-- The translate of `B` by a coset of `E`. -/
def A (E : Subgroup G) (B : Set G) (a : G ⧸ E) : Set G :=
  {x | ∃ g b : G, (g : G ⧸ E) = a ∧ b ∈ B ∧ x = g * b}

/-- A point `x` lies in the translate by the coset of `g` if and only if `g⁻¹ * x` lies in `B`. -/
theorem mem_A (h : SC ℓ E R₀ B C L) {g x : G} : x ∈ A E B (g : G ⧸ E) ↔ g⁻¹ * x ∈ B := by
  constructor
  · rintro ⟨g', b, h1, h2, rfl⟩
    have : g⁻¹ * g' ∈ E := QuotientGroup.eq.1 h1.symm
    have := h.inv _ this b h2
    simpa [mul_assoc] using this
  · intro hx
    exact ⟨g, g⁻¹ * x, rfl, hx, by simp⟩

private theorem near_A (h : SC ℓ E R₀ B C L) {g u p : G} :
    ℓ.Near (A E B (g : G ⧸ E)) u p ↔ ℓ.Near B (g⁻¹ * u) (g⁻¹ * p) := by
  unfold Len.Near
  rw [h.mem_A]
  refine and_congr_right fun _ => ⟨fun H q hq => ?_, fun H q hq => ?_⟩
  · have := H (g * q) (by rw [h.mem_A]; simpa using hq)
    rw [ℓ.D_mul]
    have e : ℓ.D u (g * q) = ℓ.D (g⁻¹ * u) q := by
      rw [← ℓ.D_mul g⁻¹ u (g * q)]
      simp
    omega
  · have := H (g⁻¹ * q) (h.mem_A.1 hq)
    simpa using this

/-- The translates of `B` are nonempty. -/
theorem ne_A (h : SC ℓ E R₀ B C L) (a : G ⧸ E) : (A E B a).Nonempty := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    obtain ⟨b, hb⟩ := h.ne
    exact ⟨g * b, g, b, rfl, hb, rfl⟩

/-- Every translate of `B` has the projection property `Len.PR` with constant `C`. -/
theorem pr_A (h : SC ℓ E R₀ B C L) (a : G ⧸ E) : ℓ.PR (A E B a) C := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    intro u v p q hp hq
    rw [h.near_A] at hp hq
    have := h.pr _ _ _ _ hp hq
    simpa using this

/-- The projection of a translate of `B` to a different one has diameter at most `C`. -/
theorem small_A (h : SC ℓ E R₀ B C L) {a b : G ⧸ E} (hab : a ≠ b) {x x' p q : G}
    (hx : x ∈ A E B b) (hx' : x' ∈ A E B b) (hp : ℓ.Near (A E B a) x p)
    (hq : ℓ.Near (A E B a) x' q) : ℓ.D p q ≤ C := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    induction b using QuotientGroup.induction_on with
    | H k =>
      rw [h.near_A] at hp hq
      rw [h.mem_A] at hx hx'
      have hg : g⁻¹ * k ∉ E := fun hk => hab (QuotientGroup.eq.2 hk)
      have := h.small _ hg _ hx _ hx' (g⁻¹ * p) (g⁻¹ * q)
        (by simpa [mul_assoc] using hp) (by simpa [mul_assoc] using hq)
      simpa using this

/-- Left multiplication by `g` maps the translate by `a` to the translate by `g • a`. -/
theorem smul_A (h : SC ℓ E R₀ B C L) (g : G) (a : G ⧸ E) {x : G} :
    g * x ∈ A E B (g • a) ↔ x ∈ A E B a := by
  induction a using QuotientGroup.induction_on with
  | H k =>
    have : g • (k : G ⧸ E) = ((g * k : G) : G ⧸ E) := rfl
    rw [this, h.mem_A, h.mem_A]
    simp [mul_assoc]

/-- Left multiplication by `g` preserves nearest points in translates of `B`. -/
theorem near_smul (h : SC ℓ E R₀ B C L) (g : G) (a : G ⧸ E) {u p : G} :
    ℓ.Near (A E B (g • a)) (g * u) (g * p) ↔ ℓ.Near (A E B a) u p := by
  induction a using QuotientGroup.induction_on with
  | H k =>
    have : g • (k : G ⧸ E) = ((g * k : G) : G ⧸ E) := rfl
    rw [this, h.near_A, h.near_A]
    simp [mul_assoc]

/-- Of the nearest points of `u` in two translates, one is close to the projection of the other. -/
theorem behrstock (h : SC ℓ E R₀ B C L) {a b : G ⧸ E} {u q q' p₀ p₀' : G}
    (hq : ℓ.Near (A E B a) u q) (hq' : ℓ.Near (A E B b) u q')
    (hp : ℓ.Near (A E B a) q' p₀) (hp' : ℓ.Near (A E B b) q p₀') :
    ℓ.D q p₀ ≤ 2 * C ∨ ℓ.D q' p₀' ≤ 2 * C := by
  have h1 := h.pr_A a u q' q p₀ hq hp
  have h2 := h.pr_A b u q q' p₀' hq' hp'
  have c1 := ℓ.D_comm q' p₀
  have c2 := ℓ.D_comm p₀' q
  omega

/-! ### The projection system on cosets and points -/

/-- The points represented by an index. -/
private def pts (E : Subgroup G) (B : Set G) : (G ⧸ E) ⊕ G → Set G
  | Sum.inl b => A E B b
  | Sum.inr u => {u}

/-- The projection sets. -/
private def proj (ℓ : Len G) (E : Subgroup G) (B : Set G) : (G ⧸ E) ⊕ G → (G ⧸ E) ⊕ G → Set G
  | Sum.inl a, i => {p | ∃ u ∈ pts E B i, ℓ.Near (A E B a) u p}
  | Sum.inr _, _ => ∅

private theorem proj_diam (h : SC ℓ E R₀ B C L) {a : G ⧸ E} {i : (G ⧸ E) ⊕ G} (hi : i ≠ Sum.inl a)
    {p q : G} (hp : p ∈ proj ℓ E B (Sum.inl a) i) (hq : q ∈ proj ℓ E B (Sum.inl a) i) :
    ℓ.D p q ≤ C := by
  obtain ⟨u, hu, hp⟩ := hp
  obtain ⟨v, hv, hq⟩ := hq
  cases i with
  | inl b => exact h.small_A (fun e => hi (by rw [e])) hu hv hp hq
  | inr w =>
    obtain rfl : u = w := hu
    obtain rfl : v = u := hv
    exact (h.pr_A a).diam hp hq

private theorem pts_ne (h : SC ℓ E R₀ B C L) (i : (G ⧸ E) ⊕ G) : (pts E B i).Nonempty := by
  cases i with
  | inl b => exact h.ne_A b
  | inr w => exact ⟨w, rfl⟩

private theorem proj_ne (h : SC ℓ E R₀ B C L) (a : G ⧸ E) (i : (G ⧸ E) ⊕ G) :
    (proj ℓ E B (Sum.inl a) i).Nonempty := by
  obtain ⟨u, hu⟩ := h.pts_ne i
  obtain ⟨p, hp⟩ := ℓ.exists_near (h.ne_A a) u
  exact ⟨p, u, hu, hp⟩

private theorem mem_pts_smul (h : SC ℓ E R₀ B C L) (g : G) (i : (G ⧸ E) ⊕ G) {x : G} :
    g * x ∈ pts E B (g • i) ↔ x ∈ pts E B i := by
  cases i with
  | inl b => exact h.smul_A g b
  | inr w =>
    change g * x = g * w ↔ x = w
    exact mul_right_inj g

private theorem mem_proj_smul (h : SC ℓ E R₀ B C L) (g : G) (y i : (G ⧸ E) ⊕ G) {x : G} :
    g * x ∈ proj ℓ E B (g • y) (g • i) ↔ x ∈ proj ℓ E B y i := by
  cases y with
  | inr w => exact Iff.rfl
  | inl a =>
    constructor
    · rintro ⟨u, hu, hp⟩
      refine ⟨g⁻¹ * u, ?_, ?_⟩
      · rw [← h.mem_pts_smul g]
        simpa using hu
      · rw [← h.near_smul g]
        simpa using hp
    · rintro ⟨u, hu, hp⟩
      exact ⟨g * u, (h.mem_pts_smul g i).2 hu, (h.near_smul g a).2 hp⟩

/-- The word metric as a metric space. -/
@[reducible] private noncomputable def met (ℓ : Len G) : MetricSpace G where
  dist u v := (ℓ.D u v : ℝ)
  dist_self u := by simp
  dist_comm u v := by rw [ℓ.D_comm]
  dist_triangle u v w := by exact_mod_cast ℓ.D_tri u v w
  eq_of_dist_eq_zero := fun {u v} h => ℓ.eq_of_D u v (by exact_mod_cast h)

private theorem edist_eq (ℓ : Len G) (u v : G) :
    (met ℓ).toPseudoMetricSpace.toPseudoEMetricSpace.toEDist.edist u v = (ℓ.D u v : ℝ≥0∞) := by
  let := met ℓ
  rw [edist_dist]
  change ENNReal.ofReal (ℓ.D u v : ℝ) = _
  exact ENNReal.ofReal_natCast _

/-- The coarse projection distances. -/
private noncomputable def dp (ℓ : Len G) (E : Subgroup G) (B : Set G) (y x z : (G ⧸ E) ⊕ G) :
    ℝ≥0∞ :=
  letI := met ℓ
  Metric.ediam (proj ℓ E B y x ∪ proj ℓ E B y z)

private theorem dp_le {y x z : (G ⧸ E) ⊕ G} {n : ℕ}
    (H : ∀ p ∈ proj ℓ E B y x ∪ proj ℓ E B y z, ∀ q ∈ proj ℓ E B y x ∪ proj ℓ E B y z,
      ℓ.D p q ≤ n) : dp ℓ E B y x z ≤ n := by
  let := met ℓ
  refine Metric.ediam_le fun p hp q hq => ?_
  rw [edist_eq]
  exact_mod_cast H p hp q hq

private theorem le_dp {y x z : (G ⧸ E) ⊕ G} {p q : G}
    (hp : p ∈ proj ℓ E B y x ∪ proj ℓ E B y z) (hq : q ∈ proj ℓ E B y x ∪ proj ℓ E B y z) :
    (ℓ.D p q : ℝ≥0∞) ≤ dp ℓ E B y x z := by
  let := met ℓ
  rw [← edist_eq]
  exact Metric.edist_le_ediam_of_mem hp hq

private theorem exists_of_lt_dp (h : SC ℓ E R₀ B C L) {y x z : (G ⧸ E) ⊕ G} (hx : x ≠ y)
    (hz : z ≠ y) {n : ℕ} (hn : C ≤ n) (H : (n : ℝ≥0∞) < dp ℓ E B y x z) :
    ∃ a, y = Sum.inl a ∧ ∃ p ∈ proj ℓ E B y x, ∃ q ∈ proj ℓ E B y z, n < ℓ.D p q := by
  by_contra hcon
  refine absurd (dp_le (n := n) ?_) (not_le.2 H)
  cases y with
  | inr w => rintro p (hp | hp) <;> exact absurd hp (Set.notMem_empty p)
  | inl a =>
    have key : ∀ p ∈ proj ℓ E B (Sum.inl a) x, ∀ q ∈ proj ℓ E B (Sum.inl a) z, ℓ.D p q ≤ n := by
      intro p hp q hq
      by_contra h'
      exact hcon ⟨a, rfl, p, hp, q, hq, not_le.1 h'⟩
    rintro p (hp | hp) q (hq | hq)
    · exact (h.proj_diam hx hp hq).trans hn
    · exact key p hp q hq
    · rw [ℓ.D_comm]
      exact key q hq p hp
    · exact (h.proj_diam hz hp hq).trans hn

private theorem dp_smul (h : SC ℓ E R₀ B C L) (g : G) (y x z : (G ⧸ E) ⊕ G) :
    dp ℓ E B (g • y) (g • x) (g • z) = dp ℓ E B y x z := by
  let := met ℓ
  have key : ∀ (g : G) (y x z : (G ⧸ E) ⊕ G),
      dp ℓ E B (g • y) (g • x) (g • z) ≤ dp ℓ E B y x z := by
    intro g y x z
    refine Metric.ediam_le fun p hp q hq => ?_
    have hp' : g⁻¹ * p ∈ proj ℓ E B y x ∪ proj ℓ E B y z := by
      rcases hp with hp | hp
      · exact Or.inl ((h.mem_proj_smul g y x).1 (by simpa using hp))
      · exact Or.inr ((h.mem_proj_smul g y z).1 (by simpa using hp))
    have hq' : g⁻¹ * q ∈ proj ℓ E B y x ∪ proj ℓ E B y z := by
      rcases hq with hq | hq
      · exact Or.inl ((h.mem_proj_smul g y x).1 (by simpa using hq))
      · exact Or.inr ((h.mem_proj_smul g y z).1 (by simpa using hq))
    have := le_dp hp' hq'
    rw [ℓ.D_mul] at this
    rw [edist_eq]
    exact this
  refine le_antisymm (key g y x z) ?_
  have := key g⁻¹ (g • y) (g • x) (g • z)
  simpa using this

private theorem axioms (h : SC ℓ E R₀ B C L) :
    ProjectionComplex.ProjectionAxioms (dp ℓ E B) ((5 * C + 1 : ℕ) : ℝ≥0∞) where
  diagonal := by
    intro y x hx
    refine dp_le ?_
    cases y with
    | inr w => rintro p (hp | hp) <;> exact absurd hp (Set.notMem_empty p)
    | inl a =>
      rintro p (hp | hp) q (hq | hq) <;>
        exact (h.proj_diam hx hp hq).trans (by omega)
  behrstock := by
    intro y x z hx hz hxz H
    by_contra H'
    rw [not_le] at H'
    obtain ⟨a, rfl, p, ⟨v, hv, hp⟩, q, ⟨u, hu, hq⟩, hpq⟩ := h.exists_of_lt_dp hx hz (by omega) H
    obtain ⟨b, rfl, p', ⟨v', hv', hp'⟩, q', ⟨u', hu', hq'⟩, hpq'⟩ :=
      h.exists_of_lt_dp hx.symm hxz.symm (by omega) H'
    obtain ⟨q₁, hq₁⟩ := ℓ.exists_near (h.ne_A b) u
    obtain ⟨s, hs⟩ := ℓ.exists_near (h.ne_A a) q₁
    obtain ⟨s', hs'⟩ := ℓ.exists_near (h.ne_A b) q
    have b0 := h.behrstock hq hq₁ hs hs'
    have b1 : ℓ.D p s ≤ C := h.proj_diam hx ⟨v, hv, hp⟩ ⟨q₁, hq₁.1, hs⟩
    have b2 : ℓ.D p' s' ≤ C := h.proj_diam hx.symm ⟨v', hv', hp'⟩ ⟨q, hq.1, hs'⟩
    have b3 : ℓ.D q' q₁ ≤ C := h.proj_diam hxz.symm ⟨u', hu', hq'⟩ ⟨u, hu, hq₁⟩
    have t1 := ℓ.D_tri p s q
    have t2 := ℓ.D_tri p' s' q'
    have t3 := ℓ.D_tri s' q₁ q'
    have c1 := ℓ.D_comm s q
    have c2 := ℓ.D_comm s' q₁
    have c3 := ℓ.D_comm q₁ q'
    omega
  finite := by
    intro x z
    obtain ⟨u, hu⟩ := h.pts_ne x
    obtain ⟨v, hv⟩ := h.pts_ne z
    refine ((h.fin u (ℓ.D u v + C)).image Sum.inl).subset ?_
    rintro y ⟨hx, hz, H⟩
    obtain ⟨a, rfl, p, hp, q, hq, hpq⟩ := h.exists_of_lt_dp hx.symm hz.symm (by omega) H
    obtain ⟨p₁, hp₁⟩ := ℓ.exists_near (h.ne_A a) u
    obtain ⟨q₁, hq₁⟩ := ℓ.exists_near (h.ne_A a) v
    have b1 : ℓ.D p p₁ ≤ C := h.proj_diam hx.symm hp ⟨u, hu, hp₁⟩
    have b2 : ℓ.D q₁ q ≤ C := h.proj_diam hz.symm ⟨v, hv, hq₁⟩ hq
    have t1 := ℓ.D_tri p p₁ q
    have t2 := ℓ.D_tri p₁ q₁ q
    have h1 := h.pr_A a u v p₁ q₁ hp₁ hq₁
    obtain ⟨g, b, h2, h3, h4⟩ := hp₁.1
    refine ⟨a, ⟨g, b, h2, h3, ?_⟩, rfl⟩
    rw [← h4]
    omega
  symmetry := by
    intro y x z _ _
    unfold dp
    rw [Set.union_comm]
  triangle := by
    intro y x z w hx hz hw
    let := met ℓ
    cases y with
    | inr w' =>
      refine (dp_le (n := 0) ?_).trans (by simp)
      rintro p (hp | hp) <;> exact absurd hp (Set.notMem_empty p)
    | inl a =>
      obtain ⟨t, ht⟩ := h.proj_ne a z
      refine Metric.ediam_le fun p hp q hq => ?_
      have m1 : ∀ p ∈ proj ℓ E B (Sum.inl a) x, edist p t ≤ dp ℓ E B (Sum.inl a) x z := by
        intro p hp
        rw [edist_eq]
        exact le_dp (Or.inl hp) (Or.inr ht)
      have m2 : ∀ p ∈ proj ℓ E B (Sum.inl a) w, edist t p ≤ dp ℓ E B (Sum.inl a) z w := by
        intro p hp
        rw [edist_eq]
        exact le_dp (Or.inl ht) (Or.inr hp)
      rcases hp with hp | hp <;> rcases hq with hq | hq
      · refine le_trans ?_ le_self_add
        rw [edist_eq]
        exact le_dp (Or.inl hp) (Or.inl hq)
      · exact (edist_triangle p t q).trans (add_le_add (m1 p hp) (m2 q hq))
      · rw [edist_comm]
        exact (edist_triangle q t p).trans (add_le_add (m1 q hq) (m2 p hp))
      · refine le_trans ?_ le_add_self
        rw [edist_eq]
        exact le_dp (Or.inr hp) (Or.inr hq)

private theorem dp_lt_top (h : SC ℓ E R₀ B C L) {y x z : (G ⧸ E) ⊕ G} (hx : x ≠ y) (hz : z ≠ y) :
    dp ℓ E B y x z < ⊤ := by
  cases y with
  | inr w =>
    refine (dp_le (n := 0) ?_).trans_lt (by simp)
    rintro p (hp | hp) <;> exact absurd hp (Set.notMem_empty p)
  | inl a =>
    by_contra H
    rw [not_lt, top_le_iff] at H
    obtain ⟨p₁, hp₁⟩ := h.proj_ne a x
    obtain ⟨q₁, hq₁⟩ := h.proj_ne a z
    obtain ⟨-, -, p, hp, q, hq, hpq⟩ := h.exists_of_lt_dp hx hz (n := C + ℓ.D p₁ q₁ + C)
      (by omega) (by rw [H]; exact ENNReal.natCast_lt_top _)
    have b1 := h.proj_diam hx hp hp₁
    have b2 := h.proj_diam hz hq₁ hq
    have t1 := ℓ.D_tri p p₁ q
    have t2 := ℓ.D_tri p₁ q₁ q
    omega

private theorem ediam_nat (ℓ : Len G) (s : Set G)
    (hs : (letI := met ℓ; Metric.ediam s) < ⊤) :
    ∃ n : ℕ, (letI := met ℓ; Metric.ediam s) = n := by
  classical
  let := met ℓ
  rcases s.eq_empty_or_nonempty with rfl | ⟨x, hx⟩
  · exact ⟨0, by simp⟩
  obtain ⟨M, hM⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 hs
  have hbd : ∀ p ∈ s, ∀ q ∈ s, ℓ.D p q ≤ ⌈M⌉₊ := by
    intro p hp q hq
    have h1 : (ℓ.D p q : ℝ≥0∞) ≤ M := by
      rw [← edist_eq]
      exact (Metric.edist_le_ediam_of_mem hp hq).trans hM.1.le
    have h2 : (ℓ.D p q : ℝ≥0) ≤ M := by exact_mod_cast h1
    exact_mod_cast h2.trans (Nat.le_ceil M)
  have hne : ∃ n, ∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = n := ⟨_, x, hx, x, hx, rfl⟩
  obtain ⟨m, ⟨p, hp, q, hq, hpq⟩, hmax⟩ : ∃ m, (∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = m) ∧
      ∀ n, (∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = n) → n ≤ m := by
    refine ⟨Nat.findGreatest (fun n => ∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = n) ⌈M⌉₊, ?_, ?_⟩
    · obtain ⟨n, hn⟩ := hne
      have hle : n ≤ ⌈M⌉₊ := by
        obtain ⟨p, hp, q, hq, rfl⟩ := hn
        exact hbd p hp q hq
      exact Nat.findGreatest_spec (P := fun n => ∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = n) hle hn
    · intro n hn
      have hle : n ≤ ⌈M⌉₊ := by
        obtain ⟨p, hp, q, hq, rfl⟩ := hn
        exact hbd p hp q hq
      exact Nat.le_findGreatest (P := fun n => ∃ p ∈ s, ∃ q ∈ s, ℓ.D p q = n) hle hn
  refine ⟨m, le_antisymm (Metric.ediam_le fun u hu v hv => ?_) ?_⟩
  · rw [edist_eq]
    exact_mod_cast hmax _ ⟨u, hu, v, hv, rfl⟩
  · rw [← hpq, ← edist_eq]
    exact Metric.edist_le_ediam_of_mem hp hq

/-- The rotations about a coset, which its elements conjugate into `R₀`; trivial about a point. -/
def rot (E R₀ : Subgroup G) : (G ⧸ E) ⊕ G → Subgroup G
  | Sum.inl a =>
    { carrier := {x | ∀ g : G, (g : G ⧸ E) = a → g⁻¹ * x * g ∈ R₀}
      mul_mem' := by
        intro x y hx hy g hg
        have := mul_mem (hx g hg) (hy g hg)
        simpa [mul_assoc] using this
      one_mem' := by
        intro g _
        simp
      inv_mem' := by
        intro x hx g hg
        have := inv_mem (hx g hg)
        simpa [mul_assoc] using this }
  | Sum.inr _ => ⊥

private theorem mem_rot_inl {a : G ⧸ E} {x : G} :
    x ∈ rot E R₀ (Sum.inl a) ↔ ∀ g : G, (g : G ⧸ E) = a → g⁻¹ * x * g ∈ R₀ := Iff.rfl

/-- An element `x` rotates about the coset of `g` if and only if `g⁻¹ * x * g` lies in `R₀`. -/
theorem mem_rot_mk (h : SC ℓ E R₀ B C L) {g x : G} :
    x ∈ rot E R₀ (Sum.inl (g : G ⧸ E)) ↔ g⁻¹ * x * g ∈ R₀ := by
  rw [mem_rot_inl]
  refine ⟨fun H => H g rfl, fun H k hk => ?_⟩
  have hk' : k⁻¹ * g ∈ E := QuotientGroup.eq.1 hk
  have := h.nor _ hk' _ H
  simpa [mul_assoc] using this

private theorem normalClosure_le (h : SC ℓ E R₀ B C L) :
    Subgroup.normalClosure (R₀ : Set G) ≤
      Subgroup.closure (⋃ a, (rot E R₀ a : Set G)) := by
  unfold Subgroup.normalClosure
  refine Subgroup.closure_mono ?_
  intro x hx
  rw [Group.mem_conjugatesOfSet_iff] at hx
  obtain ⟨ρ, hρ, hc⟩ := hx
  obtain ⟨c, rfl⟩ := isConj_iff.1 hc
  refine Set.mem_iUnion.2 ⟨Sum.inl (c : G ⧸ E), ?_⟩
  change c * ρ * c⁻¹ ∈ rot E R₀ (Sum.inl (c : G ⧸ E))
  rw [h.mem_rot_mk]
  simpa [mul_assoc] using hρ

/-- The rotations about a coset move the points of its translate far. -/
private theorem far_A (h : SC ℓ E R₀ B C L) {a : G ⧸ E} {ρ x : G} (hρ : ρ ∈ rot E R₀ (Sum.inl a))
    (hρ1 : ρ ≠ 1) (hx : x ∈ A E B a) : L ≤ ℓ.D x (ρ * x) := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.mem_rot_mk] at hρ
    rw [h.mem_A] at hx
    have := h.far _ hρ (fun e => hρ1 (by
      have : ρ = g * (g⁻¹ * ρ * g) * g⁻¹ := by group
      rw [this, e]; simp)) _ hx
    rw [← ℓ.D_mul g] at this
    simpa [mul_assoc] using this

/-- Greendlinger lemma: a translate of `B` has projections of `u` and `n * u` almost `L` apart. -/
theorem gl (h : SC ℓ E R₀ B C L) (hL : 10000 * (C + 1) ≤ L) {n : G}
    (hn : n ∈ Subgroup.normalClosure (R₀ : Set G)) (hn1 : n ≠ 1) (u : G) :
    ∃ a p q, ℓ.Near (A E B a) u p ∧ ℓ.Near (A E B a) (n * u) q ∧
      L ≤ ℓ.D p q + 200 * (C + 1) := by
  classical
  set θ : ℝ≥0 := ((5 * C + 1 : ℕ) : ℝ≥0) with hθ
  have hθ' : ((5 * C + 1 : ℕ) : ℝ≥0∞) = (θ : ℝ≥0∞) := by rw [hθ]; norm_cast
  have hax := h.axioms
  rw [hθ'] at hax
  obtain ⟨d, hd, hb, he, -, hπ⟩ :=
    @ProjectionComplex.exists_strongProjectionDistances_of_projectionAxioms.{u, u, 0}
      ((G ⧸ E) ⊕ G) (fun _ => G) (fun _ => met ℓ) θ (dp ℓ E B) hax
  obtain ⟨π', -, hdiam, -⟩ := hπ (fun y i => proj ℓ E B y i) (fun y x z _ _ => rfl)
  have hθr : (θ : ℝ) = 5 * C + 1 := by rw [hθ]; push_cast; ring
  have htop : ∀ y x z, x ≠ y → z ≠ y → d y x z < ⊤ := fun y x z hx hz =>
    (hb y x z hx hz).2.trans_lt (ENNReal.add_lt_top.2 ⟨h.dp_lt_top hx hz, by
      exact ENNReal.mul_lt_top (by simp) (by simp)⟩)
  have hint : ∀ y x z, x ≠ y → z ≠ y → ∃ m : ℕ, d y x z = m := by
    intro y x z hx hz
    rw [hdiam y x z hx hz]
    refine ediam_nat ℓ _ ?_
    rw [← hdiam y x z hx hz]
    exact htop y x z hx hz
  let d' : (G ⧸ E) ⊕ G → (G ⧸ E) ⊕ G → (G ⧸ E) ⊕ G → ℝ := fun y x z =>
    if x = y ∨ z = y then 0 else (d y x z).toReal
  have hd' : ∀ y x z, x ≠ y → z ≠ y → d' y x z = (d y x z).toReal := fun y x z hx hz =>
    ite_eq_right (by simp [hx, hz])
  let t : ℝ := 11 * (θ : ℝ)
  have ht : ((11 : ℝ≥0∞) * (θ : ℝ≥0∞)).toReal = t := by simp [t]
  have httop : (11 : ℝ≥0∞) * (θ : ℝ≥0∞) ≠ ⊤ := by
    exact (ENNReal.mul_lt_top (by simp) (by simp)).ne
  have hlt : ∀ y x z, x ≠ y → z ≠ y → (t < d' y x z ↔ (11 : ℝ≥0∞) * (θ : ℝ≥0∞) < d y x z) := by
    intro y x z hx hz
    rw [hd' y x z hx hz, ← ht]
    exact ENNReal.toReal_lt_toReal httop (htop y x z hx hz).ne
  have S : StrongProj d' t := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro y x z hx hz
      rw [hd' y x z hx hz, hd' y z x hz hx, hd.symmetry y x z hx hz]
    · intro y x z w hx hz hw
      rw [hd' y x w hx hw, hd' y x z hx hz, hd' y z w hz hw,
        ← ENNReal.toReal_add (htop y x z hx hz).ne (htop y z w hz hw).ne]
      exact ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨htop y x z hx hz, htop y z w hz hw⟩).ne
        (hd.triangle y x z w hx hz hw)
    · intro y x z hx hz hxz H w hw
      rw [hlt y x z hx hz] at H
      rw [hd' z x w hxz hw, hd' z y w hz.symm hw, hd.strong y x z hx hz hxz H w hw]
    · intro y x hx
      rw [hd' y x x hx hx, ← ht]
      exact ENNReal.toReal_mono httop (hd.diagonal y x hx)
    · intro y x z
      change 0 ≤ (if x = y ∨ z = y then (0 : ℝ) else (d y x z).toReal)
      split_ifs
      · exact le_rfl
      · exact ENNReal.toReal_nonneg
    · intro x z
      refine (hd.finite x z).subset ?_
      rintro y ⟨h1, h2, h3⟩
      exact ⟨h1, h2, (hlt y x z h1.symm h2.symm).1 h3⟩
  have hle : ∀ y x z, x ≠ y → z ≠ y → (dp ℓ E B y x z).toReal ≤ d' y x z + 2 * θ := by
    intro y x z hx hz
    have h1 := (hb y x z hx hz).1
    rw [tsub_le_iff_right] at h1
    have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨htop y x z hx hz, by
      exact ENNReal.mul_lt_top (by simp) (by simp)⟩).ne h1
    rw [ENNReal.toReal_add (htop y x z hx hz).ne (ENNReal.mul_lt_top (by simp) (by simp)).ne] at h2
    rw [hd' y x z hx hz]
    simpa using h2
  have hge : ∀ y x z, x ≠ y → z ≠ y → d' y x z ≤ (dp ℓ E B y x z).toReal + 2 * θ := by
    intro y x z hx hz
    have h1 := (hb y x z hx hz).2
    have h2 := ENNReal.toReal_mono (ENNReal.add_lt_top.2 ⟨h.dp_lt_top hx hz, by
      exact ENNReal.mul_lt_top (by simp) (by simp)⟩).ne h1
    rw [ENNReal.toReal_add (h.dp_lt_top hx hz).ne
      (ENNReal.mul_lt_top (by simp) (by simp)).ne] at h2
    rw [hd' y x z hx hz]
    simpa using h2
  have hLr : (10000 : ℝ) * (C + 1) ≤ L := by exact_mod_cast hL
  have hC0 : (0 : ℝ) ≤ C := Nat.cast_nonneg C
  have T : StrongProj.Rot (G := G) S (rot E R₀) ((L : ℝ) - 2 * θ) := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro g a u v
      have h1 := he (MulAction.toPerm g) (fun y x z _ _ => h.dp_smul g y x z) a u v
      have h2 : d (g • a) (g • u) (g • v) = d a u v := h1
      change (if g • u = g • a ∨ g • v = g • a then (0 : ℝ)
          else (d (g • a) (g • u) (g • v)).toReal) =
        (if u = a ∨ v = a then (0 : ℝ) else (d a u v).toReal)
      rw [h2]
      simp only [smul_left_cancel_iff]
    · intro a ρ hρ
      cases a with
      | inr w =>
        have : ρ = 1 := hρ
        rw [this, one_smul]
      | inl a =>
        induction a using QuotientGroup.induction_on with
        | H g =>
          rw [h.mem_rot_mk] at hρ
          change Sum.inl (ρ • (g : G ⧸ E)) = _
          congr 1
          refine (QuotientGroup.eq.2 ?_).symm
          have := h.le hρ
          simpa [mul_assoc] using this
    · intro g a ρ hρ
      cases a with
      | inr w =>
        have : ρ = 1 := hρ
        rw [this]
        simp
      | inl a =>
        change g * ρ * g⁻¹ ∈ rot E R₀ (Sum.inl (g • a))
        rw [mem_rot_inl]
        intro k hk
        have := (mem_rot_inl.1 hρ) (g⁻¹ * k) (by
          have : ((g⁻¹ * k : G) : G ⧸ E) = g⁻¹ • (k : G ⧸ E) := rfl
          rw [this, hk, inv_smul_smul])
        simpa [mul_assoc] using this
    · intro a u hu ρ hρ hρ1
      cases a with
      | inr w => exact absurd hρ hρ1
      | inl a =>
        have hu' : ρ • u ≠ Sum.inl a := by
          intro e
          apply hu
          have h1 : ρ • (Sum.inl a : (G ⧸ E) ⊕ G) = Sum.inl a := by
            induction a using QuotientGroup.induction_on with
            | H g =>
              rw [h.mem_rot_mk] at hρ
              change Sum.inl (ρ • (g : G ⧸ E)) = _
              congr 1
              refine (QuotientGroup.eq.2 ?_).symm
              have := h.le hρ
              simpa [mul_assoc] using this
          rw [← h1] at e
          exact smul_left_cancel ρ e
        obtain ⟨p, hp⟩ := h.proj_ne a u
        have hp' : ρ * p ∈ proj ℓ E B (Sum.inl a) (ρ • u) := by
          have h1 : ρ • (Sum.inl a : (G ⧸ E) ⊕ G) = Sum.inl a := by
            induction a using QuotientGroup.induction_on with
            | H g =>
              rw [h.mem_rot_mk] at hρ
              change Sum.inl (ρ • (g : G ⧸ E)) = _
              congr 1
              refine (QuotientGroup.eq.2 ?_).symm
              have := h.le hρ
              simpa [mul_assoc] using this
          have := (h.mem_proj_smul ρ (Sum.inl a) u (x := p)).2 hp
          rwa [h1] at this
        obtain ⟨w, hw, hpw⟩ := hp
        have h1 := h.far_A hρ hρ1 hpw.1
        have h2 : (ℓ.D p (ρ * p) : ℝ≥0∞) ≤ dp ℓ E B (Sum.inl a) u (ρ • u) :=
          le_dp (Or.inl ⟨w, hw, hpw⟩) (Or.inr hp')
        have h3 := ENNReal.toReal_mono (h.dp_lt_top hu hu').ne h2
        rw [ENNReal.toReal_natCast] at h3
        have h4 := hle _ _ _ hu hu'
        have h5 : (L : ℝ) ≤ ℓ.D p (ρ * p) := by exact_mod_cast h1
        linarith
    · change 0 < 11 * (θ : ℝ)
      rw [hθr]
      linarith
    · change 100 * (11 * (θ : ℝ)) ≤ L - 2 * θ
      rw [hθr]
      linarith
    · intro a u v
      by_cases hc : u = a ∨ v = a
      · exact ⟨0, by simp [d', hc]⟩
      · push Not at hc
        obtain ⟨m, hm⟩ := hint a u v hc.1 hc.2
        exact ⟨m, by rw [hd' a u v hc.1 hc.2, hm, ENNReal.toReal_natCast]⟩
  have hx : ∀ g : G, ∀ ρ ∈ rot E R₀ (g • (Sum.inr u : (G ⧸ E) ⊕ G)), ρ = 1 := fun g ρ hρ => hρ
  have hnu : n • (Sum.inr u : (G ⧸ E) ⊕ G) ≠ Sum.inr u := by
    intro e
    have : n * u = u := Sum.inr_injective e
    exact hn1 (mul_eq_right.1 this)
  obtain ⟨c, hc1, hc2, hc3, ρ, hρ, hρ1⟩ := T.greendlinger hx (h.normalClosure_le hn) hnu
  cases c with
  | inr w => exact absurd hρ hρ1
  | inl a =>
    have h1 := hge _ _ _ hc1.symm hc2.symm
    have h2 : ((L - 200 * (C + 1) : ℕ) : ℝ≥0∞) <
        dp ℓ E B (Sum.inl a) (Sum.inr u) (n • Sum.inr u) := by
      rw [← ENNReal.toReal_lt_toReal (ENNReal.natCast_ne_top _)
        (h.dp_lt_top hc1.symm hc2.symm).ne, ENNReal.toReal_natCast,
        Nat.cast_sub (by omega)]
      push_cast
      have h3 : (L : ℝ) - 2 * θ - 2 * (11 * (θ : ℝ)) ≤ _ := hc3
      rw [hθr] at h1 h3
      linarith
    obtain ⟨a', ha', p, ⟨w, hw, hp⟩, q, ⟨w', hw', hq⟩, hpq⟩ :=
      h.exists_of_lt_dp hc1.symm hc2.symm (by omega) h2
    obtain rfl : a = a' := Sum.inl_injective ha'
    obtain rfl : w = u := hw
    obtain rfl : w' = n * w := hw'
    exact ⟨a, p, q, hp, hq, by omega⟩

end SC

end PrimeOrderSubgroups
