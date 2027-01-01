/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimumConditionCountable.CyclicAxes

/-!
# Torsion subgroups and simultaneous rotations at two families of vertices

Fixed points of torsion subgroups and rotation systems on two orbits of cyclic vertices.
-/

/-! ## Orbits of torsion subgroups -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {g h : G} {p : I}
  {A : Subgroup G}

private theorem elliptic (hi : X.Isometric G) (hg : IsOfFinOrder g) (p : I) :
    X.D (g⁻¹ • p) (g • p) ≤ X.D p (g • p) + 2 * X.δ := by
  rw [← hi g, smul_inv_smul, ← mul_smul]
  by_contra! h
  have ht := pos_gain hi (show X.Gain g p (2 * X.δ) from h)
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  have h1 := ht (n-1)
  rw [Nat.sub_add_cancel hn, disp, disp, he, one_smul, X.self] at h1
  omega

private theorem inv_dist (hi : X.Isometric G) (g : G) (p : I) :
    X.D p (g⁻¹ • p) = X.D p (g • p) := by
  rw [← hi g, smul_inv_smul, X.symm]

private theorem pull_apart (hi : X.Isometric G) (hg : IsOfFinOrder g)
    (h2 : X.D p (h • p) + 12 * X.δ < X.D (g • p) (h • p)) :
    2 * X.D (g • p) (h • p) ≤ X.D ((g⁻¹ * h) • p) (h • p) + X.D p (g • p) + 2 * X.δ := by
  have he := elliptic hi hg p
  have h3 := X.quad (g • p) (h • p) (g⁻¹ • p) p
  rw [X.symm (g • p) (g⁻¹ • p), X.symm (g⁻¹ • p) p, inv_dist hi, X.symm (h • p) p,
    X.symm (g • p) p] at h3
  have h4 := X.quad (g⁻¹ • p) (h • p) ((g⁻¹ * h) • p) p
  rw [mul_smul, hi, X.symm (g⁻¹ • p) p, inv_dist hi, X.symm (h • p) p,
    ← hi g (g⁻¹ • h • p) p, smul_inv_smul, X.symm (h • p) (g • p)] at h4
  rw [mul_smul, X.symm (g⁻¹ • h • p) (h • p)]
  rw [X.symm (h • p) (g⁻¹ • p)] at h3
  omega

private theorem elliptic_pair (hi : X.Isometric G) (hg : IsOfFinOrder g) (hh : IsOfFinOrder h)
    (ht : IsOfFinOrder (g⁻¹ * h)) (p : I) :
    X.D (g • p) (h • p) ≤ max (X.D p (g • p)) (X.D p (h • p)) + 12 * X.δ := by
  by_contra! he
  have h1 := pull_apart hi hg (h := h) (p := p) (by omega)
  have h2 := elliptic hi hh p
  have h3 := elliptic hi ht p
  have h4 := X.quad ((g⁻¹ * h) • p) (h • p) (h⁻¹ • p) p
  have h5 := X.quad ((g⁻¹ * h) • p) (h⁻¹ • p) ((h⁻¹ * g) • p) p
  have h6 : X.D p ((g⁻¹ * h) • p) = X.D (g • p) (h • p) := by
    rw [mul_smul, ← hi g, smul_inv_smul]
  have h7 : X.D p ((h⁻¹ * g) • p) = X.D (g • p) (h • p) := by
    rw [mul_smul, ← hi h, smul_inv_smul, X.symm]
  have h8 : X.D (h⁻¹ • p) ((h⁻¹ * g) • p) = X.D p (g • p) := by rw [mul_smul, hi]
  rw [h6, mul_inv_rev, inv_inv, X.symm ((h⁻¹ * g) • p)] at h3
  rw [X.symm (h⁻¹ • p) p, inv_dist hi, X.symm (h • p) p,
    X.symm ((g⁻¹ * h) • p) p, h6, X.symm (h • p) (h⁻¹ • p)] at h4
  rw [X.symm ((h⁻¹ * g) • p) p, h7, X.symm (h⁻¹ • p) p, inv_dist hi,
    X.symm ((g⁻¹ * h) • p) p, h6, h8] at h5
  omega

private theorem middle_torsion (hi : X.Isometric G) (ht : ∀ g ∈ A, IsOfFinOrder g)
    (hg : g ∈ A) (hh : h ∈ A) {v : I} (hv : X.Between p v (h • p))
    (h1 : X.D p (g • p) ≤ X.D p v) (h2 : X.D p v ≤ X.D v (h • p)) :
    X.D v (g • v) ≤ 26 * X.δ := by
  have h3 := elliptic_pair hi (ht _ hg) (ht _ hh) (ht _ (A.mul_mem (A.inv_mem hg) hh)) p
  have h4 := elliptic_pair hi (ht _ (A.inv_mem hg)) (ht _ hh)
    (ht _ (A.mul_mem (A.inv_mem (A.inv_mem hg)) hh)) p
  rw [inv_dist hi, ← hi g (g⁻¹ • p), smul_inv_smul] at h4
  have h5 := elliptic_pair hi (ht _ hh) (ht _ (A.mul_mem hg hh))
    (ht _ (A.mul_mem (A.inv_mem hh) (A.mul_mem hg hh))) p
  rw [mul_smul] at h5
  have h6 := X.quad p (g • v) (g • p) (g • h • p)
  rw [hi, hi, hi, X.symm v p] at h6
  have h7 := X.quad (h • p) (g • v) (g • p) (g • h • p)
  rw [hi, hi, hi, X.symm v p, X.symm (h • p) (g • p)] at h7
  have h8 := X.quad v (g • v) p (h • p)
  rw [X.symm v p, X.symm (g • v) p, X.symm (g • v) (h • p)] at h8
  unfold Between at hv
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Net

/-! ## Common fixed points of periodic subgroups -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net MulAction

variable {I G H : Type} [Group G] [Group H] [MulAction G I] {X : Net I} {A : Subgroup G}

namespace Net

private theorem torsion_bound (hi : X.Isometric G) (hac : X.Acyl G) (ht : ∀ g ∈ A, IsOfFinOrder g)
    (p : I) : ∃ n, ∀ h ∈ A, X.D p (h • p) ≤ n := by
  classical
  by_contra! hu
  have hinf : Infinite A := by
    by_contra! hf
    obtain ⟨N,hN⟩ := (Set.finite_range (fun g : A => X.D p (g.val • p))).bddAbove
    obtain ⟨h,hh,hb⟩ := hu N
    exact hb.not_ge (hN ⟨⟨h,hh⟩, rfl⟩)
  obtain ⟨N,M,hM⟩ := hac (26 * X.δ)
  let F := Infinite.natEmbedding A
  let B := Finset.range (M+1)
  let g (i : ℕ) := (F i).val
  let R := B.sup fun i => X.D p (g i • p)
  obtain ⟨h,hh,hl⟩ := hu (2 * (R + N))
  obtain ⟨v,hv⟩ := X.road.line p (h • p)
  have short (i : ℕ) (hlow : R ≤ i) (hhigh : i ≤ R + N) (j : ℕ) (hj : j ∈ B) :
      X.D (v i) (g j • v i) ≤ 26 * X.δ := by
    have h1 : X.D p (v i) = i := hv.initial (by change i ≤ X.D p (h • p); omega)
    have h2 : X.D (v i) (h • p) = X.D p (h • p) - i := hv.final
      (by change i ≤ X.D p (h • p); omega)
    have h3 : X.D p (g j • p) ≤ R := Finset.le_sup (f := fun i => X.D p (g i • p)) hj
    exact middle_torsion (p := p) (g := g j) hi ht (F j).property hh (by unfold Between; omega)
      (by omega) (by omega)
  have hN : N ≤ X.D (v R) (v (R+N)) := by
    have he : X.D (v R) (v (R+N)) = R+N-R := hv.dist _ _ (by omega)
      (by change R + N ≤ X.D p (h • p); omega)
    omega
  obtain ⟨S,hS,hs⟩ := hM _ _ hN
  have hsub : B.image g ⊆ S := by
    intro u hu
    obtain ⟨i,hi',rfl⟩ := Finset.mem_image.mp hu
    exact hs ⟨short R le_rfl (by omega) i hi', short _ (by omega) le_rfl i hi'⟩
  have hc := (Finset.card_le_card hsub).trans hS
  have hg : Function.Injective g := A.subtype_injective.comp F.injective
  rw [Finset.card_image_of_injective _ hg, Finset.card_range] at hc
  omega

end Net

/- In a finite group, if each nonidentity motion has exactly one fixed point, these points
are all the same. Count fixed points on their union, leaving all other vertices aside. -/
private theorem finite_fixed [Finite G] (hp : System.FreePairs G I)
    (he : ∀ g : G, ∃ x : I, g • x = x)
    (u : G) (hu : u ≠ 1) : ∃ p : I, ∀ g : G, g • p = p := by
  classical
  let F := {x : I | ∃ g : G, g ≠ 1 ∧ g • x = x}
  have hm (g : G) (x : F) : g • x.val ∈ F := by
    obtain ⟨k,hk,he⟩ := x.property
    exact ⟨g * k * g⁻¹, by simpa [mul_inv_eq_one] using hk, by rw [mul_smul,
      inv_smul_smul, mul_smul, he]⟩
  let : MulAction G F := {
    smul := fun g x => ⟨g • x.val, hm g x⟩
    one_smul := fun x => Subtype.ext (one_smul G x.val)
    mul_smul := fun g h x => Subtype.ext (mul_smul g h x.val) }
  choose k hk hfix using (fun x : F => x.property)
  have hinj : Function.Injective k := by
    intro x y heq
    apply Subtype.ext
    by_contra hn
    exact hk x (hp _ _ _ hn (hfix x) (by rw [heq]; exact hfix y))
  let : Finite F := Finite.of_injective k hinj
  let := Fintype.ofFinite F
  let := Fintype.ofFinite G
  let (g : G) : Fintype (fixedBy F g) := Fintype.ofFinite _
  let := Fintype.ofFinite (Quotient (orbitRel G F))
  have hle := Fintype.card_le_of_injective k hinj
  have count (g : G) : Fintype.card (fixedBy F g) = if g = 1 then Fintype.card F else 1 := by
    split_ifs with h
    · subst g
      apply Fintype.card_congr
      exact ⟨Subtype.val, fun x => ⟨x, one_smul G x⟩, fun _ => rfl, fun _ => rfl⟩
    obtain ⟨x, hx⟩ := he g
    refine Fintype.card_eq_one_iff.mpr ⟨⟨⟨x,g,h,hx⟩,Subtype.ext hx⟩, ?_⟩
    intro y
    apply Subtype.ext
    apply Subtype.ext
    by_contra hn
    exact h (hp g _ _ hn (congrArg Subtype.val (show g • y.val = y.val from y.property)) hx)
  have hc := sum_card_fixedBy_eq_card_orbits_mul_card_group G F
  have heq' (g : G) : Fintype.card (fixedBy F g) + (if g = 1 then 1 else 0) =
      (if g = 1 then Fintype.card F else 0) + 1 := by rw [count]; split <;> omega
  have hsum := Finset.sum_congr (s₁ := Finset.univ) rfl (fun g _ => heq' g)
  rw [Finset.sum_add_distrib, hc, Finset.sum_add_distrib] at hsum
  simp only [Finset.sum_ite_eq', Finset.mem_univ, ite_true, Finset.sum_const, Finset.card_univ,
    smul_eq_mul, mul_one] at hsum
  obtain ⟨v,hv⟩ := he u
  let p : F := ⟨v,u,hu,hv⟩
  have hpos : 0 < Fintype.card F := Fintype.card_pos_iff.mpr ⟨p⟩
  have hsz : Fintype.card F = 1 := by
    have h1 := Fintype.card_pos (α := G)
    by_contra! hn
    have h2 : 2 ≤ Fintype.card (Quotient (orbitRel G F)) := by
      by_contra! hb
      have := Nat.mul_le_mul_right (Fintype.card G)
        (show Fintype.card (Quotient (orbitRel G F)) ≤ 1 by omega)
      omega
    have := Nat.mul_le_mul_right (Fintype.card G) h2
    omega
  obtain ⟨q,hq⟩ := Fintype.card_eq_one_iff.mp hsz
  exact ⟨q.val, fun g => congrArg Subtype.val (hq (g • q))⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## An intermediate cyclic vertex for a pair of generators -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Rotations.System Subgroup

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t x y z : G} {A : Subgroup G}

private theorem Picture.common (d : Picture f t) (ht : ∀ g ∈ A, IsOfFinOrder g) (u : G) (hu : u ∈ A)
    (hne : u ≠ 1) : ∃ p : d.I, ∀ g ∈ A, g • p = p := by
  obtain ⟨_, hb⟩ := torsion_bound (X := d.net) d.move d.acyl ht d.p
  rcases d.bounded hb with hf | h
  · have hp : FreePairs A d.I := by
      intro g x y hn hx hy
      exact Subtype.ext (d.free g.val x y hn hx hy)
    have he (g : A) : ∃ p : d.I, g • p = p := d.torsion g (ht _ g.property)
    obtain ⟨p, hh⟩ := finite_fixed hp he ⟨u,hu⟩ (fun h => hne (congrArg Subtype.val h))
    exact ⟨p, fun g hg => hh ⟨g,hg⟩⟩
  exact h

private theorem Picture.mixed (d : Picture f t) (hx : x ∈ A) (hy : y ∈ A) (hn : ¬ Commute x y)
    (hp : ¬ ∃ g, x ∈ cj g f.range ∧ y ∈ cj g f.range) :
    ∃ g ∈ A, ¬ IsOfFinOrder g := by
  by_contra! ht
  have hne : x ≠ 1 := by rintro rfl; exact hn (Commute.one_left _)
  obtain ⟨p, hh⟩ := d.common ht x hx hne
  by_cases h : ∃ g : G, g • d.p = p
  · obtain ⟨g, rfl⟩ := h
    exact hp ⟨g, by rw [← d.base, moves]; exact hh _ hx, by rw [← d.base, moves]; exact hh _ hy⟩
  obtain ⟨i, he⟩ := Subgroup.mem_zpowers_iff.mp ((d.small p h _ (hh x hx) hne).2 _ (hh y hy))
  apply hn
  rw [← he]
  exact (Commute.refl x).zpow_right _

/-- A fine cyclic cusp with infinitely many rotations in `A` and movers in both `A` and `zA`. -/
public structure Access (f : H →* G) (t : G) (A : Subgroup G) (z : G) where
  /-- The generator of the cusp stabilizer. -/
  a : G
  /-- The action with a cyclic cusp. -/
  C : Cusp f t a
  /-- The action is fine at the cusp vertex. -/
  fine : FineAt G C.X.D C.c
  /-- Infinitely many elements of the prescribed subgroup fix the cusp vertex. -/
  infinite : {r : G | r ∈ A ∧ r • C.c = C.c}.Infinite
  /-- An element of the prescribed subgroup moving the cusp vertex. -/
  u : G
  /-- The element `u` belongs to `A`. -/
  inside : u ∈ A
  /-- The element `u` does not fix the cusp vertex. -/
  moves : u • C.c ≠ C.c
  /-- An element of `zA` moving the cusp vertex. -/
  v : G
  /-- The element `v` belongs to the coset `zA`. -/
  outside : z⁻¹ * v ∈ A
  /-- The element `v` does not fix the cusp vertex. -/
  other : v • C.c ≠ C.c

/-- In a picture over a group `H` with the minimum condition on subgroups and no involutions, if `A`
contains two noncommuting elements lying in no common conjugate of the image of `H` under `f`,
then `Access f t A z` is nonempty for every `z`. -/
public theorem Picture.access (d : Picture f t) (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H)
    (hx : x ∈ A) (hy : y ∈ A) (hn : ¬ Commute x y)
    (hp : ¬ ∃ g, x ∈ cj g f.range ∧ y ∈ cj g f.range) (z : G) : Nonempty (Access f t A z) := by
  obtain ⟨g, hg, ht⟩ := d.mixed hx hy hn hp
  obtain ⟨a, ha, hm, hinf⟩ := d.primitive hw ht
  obtain ⟨b⟩ := d.axis hw hinf (d.rigid hw ho ha hm hinf)
  let C := b.orbit.cusp
  have hc : g • C.c = C.c := by rw [← MulAction.mem_stabilizer_iff, C.axis]; exact hm
  have hI : {r : G | r ∈ A ∧ r • C.c = C.c}.Infinite := by
    apply Set.infinite_of_injOn_mapsTo (Net.pow_injective ht).injOn _ Set.infinite_univ
    intro i _
    exact ⟨A.zpow_mem hg _, MulAction.mem_stabilizer_iff.mp
      ((MulAction.stabilizer G C.c).zpow_mem (MulAction.mem_stabilizer_iff.mpr hc) i)⟩
  obtain ⟨u, hu, hu'⟩ : ∃ u ∈ A, u • C.c ≠ C.c := by
    by_contra! he
    have belongs (w : G) (hw : w ∈ A) : w ∈ zpowers a := by
      rw [← C.axis, MulAction.mem_stabilizer_iff]; exact he w hw
    obtain ⟨i,rfl⟩ := mem_zpowers_iff.mp (belongs x hx)
    obtain ⟨j,rfl⟩ := mem_zpowers_iff.mp (belongs y hy)
    exact hn (((Commute.refl a).zpow_left _).zpow_right _)
  by_cases hz : z • C.c = C.c
  · have hzu : (z * u) • C.c ≠ C.c := by
      intro he
      rw [mul_smul] at he
      exact hu' (smul_left_cancel z (he.trans hz.symm))
    exact ⟨⟨a,C,b.fine,hI,u,hu,hu',z*u,by simpa using hu,hzu⟩⟩
  exact ⟨⟨a,C,b.fine,hI,u,hu,hu',z,by simp,hz⟩⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Filling two families at once -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System Sum

variable {G H : Type} [Group G] [Group H] {f : H →* G} {t a b : G}

/-- A second periodic strip with displacement large compared with overlap in a cusp action. -/
public structure Double (C : Cusp f t a) (b : G) where
  /-- The periodic strip. -/
  T : Strip C.X b
  /-- Each nonidentity element of the period group acts with unbounded orbits. -/
  run : T.Runs
  /-- At any fixed radius the strip has bounded overlap with distinct translates. -/
  bound : ∀ r, ∃ m, T.Bounded r m
  /-- A common bound holds for joins in the second strip. -/
  joined : ∃ n, T.Joined n
  /-- A quasiconvexity bound for the strip. -/
  k : ℕ
  /-- Every segment joining points of the strip stays within `k` of the strip. -/
  convex : T.Convex k
  /-- The bound on overlap of thickened fibres. -/
  m : ℕ
  /-- At radius `k + 4δ`, overlap with the distinguished fibre has diameter at most `m`. -/
  overlap : T.cones.Overlap (Strip.origin b) (k + 4 * C.X.δ) m
  /-- Every nontrivial power displaces all strip points beyond the bypass threshold. -/
  large : ∀ r ∈ Subgroup.zpowers b, r ≠ 1 → ∀ x ∈ T.S, Cone.need C.X k m < C.X.D x (r • x)

namespace Double

variable {C : Cusp f t a} (D : Double C b)

private abbrev V (_D : Double C b) := C.I ⊕ Strip.Index b

private noncomputable def Y : Net D.V := D.T.cones.net D.convex.all

private theorem iso : D.Y.Isometric G := D.T.cones.action D.T.equiv C.iso D.convex.all

private theorem free : FreePairs G D.V := sum_free C.free (D.run.free D.bound) D.run.separate

private theorem edge : EdgeFinite G D.Y.D := D.T.cones.new_edges D.T.incidence C.edges

private theorem fine (p : C.I) (hp : FineAt G C.X.D p) : FineAt G D.Y.D (inl p) := by
  obtain ⟨n, hn⟩ := D.joined
  exact Cone.old_fine hn.all (D.T.sparse p) C.edges hp D.convex.all D.iso D.free

private noncomputable def rot (m : ℕ) : D.V → Subgroup G
  | inl x => C.rotations m x
  | inr j => MulAction.stabilizer G j

private theorem conjugate (m : ℕ) (g : G) (p : D.V) (r : G) (hr : r ∈ D.rot m p) :
    g * r * g⁻¹ ∈ D.rot m (g • p) := by
  cases p with
  | inl x => exact C.conjugate m g x r hr
  | inr j =>
    have h : r • j = j := hr
    change (g * r * g⁻¹) • g • j = g • j
    rw [mul_smul, inv_smul_smul, mul_smul, h]

private theorem fixes (m : ℕ) (p : D.V) (r : G) (hr : r ∈ D.rot m p) : r • p = p := by
  cases p with
  | inl x => exact congrArg inl (C.fixes m x r hr)
  | inr j => exact congrArg inr (show r • j = j from hr)

private theorem new_long {r : G} (hr : r ∈ Subgroup.zpowers b) (hn : r ≠ 1) (x : D.V)
    (hx : D.Y.D (inr (Strip.origin b)) x = 1) (i : ℕ) (hi : i ≤ 3000 * D.Y.threshold)
    (h : Detour D.Y.D (inr (Strip.origin b)) x i (r • x)) : False := by
  have he := D.T.cones.edge hx
  cases x with
  | inr _ => exact he
  | inl y =>
    have h1 : y ∈ D.T.cones.F (Strip.origin b) := he
    have h2 : r • y ∈ D.T.cones.F (Strip.origin b) := by
      rw [D.T.at_origin] at h1 ⊢
      exact D.T.stable r hr y h1
    apply (D.large r hr hn y (by rwa [D.T.at_origin] at h1)).not_ge
    exact (Cone.span_detour D.convex.all D.overlap h1 h2 h).trans (Nat.mul_le_mul_right _ hi)

private theorem fan (hc : FineAt G C.X.D C.c) (ha : ¬ IsOfFinOrder a) :
    ∃ m, Cusp.Index m ∧ Fan D.Y (D.rot m) := by
  have haxis : MulAction.stabilizer G (inl C.c : D.V) = Subgroup.zpowers a := by
    rw [← C.axis]
    ext g
    simp only [MulAction.mem_stabilizer_iff, Sum.smul_inl, Sum.inl.injEq]
  obtain ⟨m, hm, hlong⟩ := Net.many_turns D.iso (D.fine _ hc) D.edge haxis ha
  refine ⟨m, hm, D.iso, D.conjugate m, D.fixes m, ?_⟩
  intro p r hr he x hx n hle hd
  have test (g : G) (y : D.V) (hy : g • y = p) :
      ∃ s ∈ D.rot m y, s ≠ 1 ∧ ∃ z, D.Y.D y z = 1 ∧ Detour D.Y.D y z n (s • z) := by
    subst p
    have h1 := D.conjugate m g⁻¹ _ r hr
    rw [inv_smul_smul, inv_inv] at h1
    refine ⟨_, h1, ?_, g⁻¹ • x, by rwa [← D.iso g, smul_inv_smul], ?_⟩
    · intro hh
      exact he (by simpa [mul_assoc] using congrArg (fun z => g * z * g⁻¹) hh)
    · simpa [mul_smul] using Net.move_detour D.iso g⁻¹ hd
  cases p with
  | inl y =>
    by_cases h : ∃ g : G, g • C.c = y
    · obtain ⟨g,hg⟩ := h
      obtain ⟨s,hs,hn,z,hz,h⟩ := test g (inl C.c) (congrArg inl hg)
      change s ∈ C.rotations m C.c at hs
      rw [C.at_centre] at hs
      exact hlong s hs hn z hz n hle h
    · change r ∈ C.rotations m y at hr
      rw [C.absent m h, Subgroup.mem_bot] at hr
      exact he hr
  | inr j =>
    obtain ⟨g,hg⟩ := Strip.visit j
    obtain ⟨s,hs,hn,z,hz,h⟩ := test g (inr (Strip.origin b)) (congrArg inr hg)
    change s ∈ MulAction.stabilizer G (Strip.origin b) at hs
    rw [MulAction.stabilizer_quotient] at hs
    exact D.new_long hs hn z hz n hle h

include D in
/-- At a fine cusp of infinite cyclic stabilizer, a double strip admits a move killing `b`. -/
public theorem move (hc : FineAt G C.X.D C.c) (ha : ¬ IsOfFinOrder a) :
    ∃ d : Plan f t, b ∈ d.s.kernel := by
  obtain ⟨m, hm, hf⟩ := D.fan hc ha
  let B : Blueprint f t := {
    I := D.V
    action := inferInstance
    X := D.Y
    p := inl C.p
    R := D.rot m
    fan := hf
    edges := D.edge
    fine := D.fine _ C.fine
    free := D.free
    torsion := by
      intro g hg
      obtain ⟨p,hp⟩ := C.torsion g hg
      exact ⟨inl p,congrArg inl hp⟩
    inj := C.inj
    base := by
      rw [← C.base]
      ext g
      simp only [MulAction.mem_stabilizer_iff, Sum.smul_inl, Sum.inl.injEq]
    mark := D.T.cones.old_edge C.mark
    small := by
      intro y hy r hr hn
      cases y with
      | inl y =>
        have h : ¬∃ g : G, g • C.p = y := by rintro ⟨g,h⟩; exact hy ⟨g,congrArg inl h⟩
        obtain ⟨h1,h2⟩ := C.small_mod m hm y h r (inl.inj hr) hn
        exact ⟨h1, fun u hu => h2 u (inl.inj hu)⟩
      | inr j => exact False.elim (hn (show r • j = j from inr.inj hr))
    inactive := C.absent m C.different }
  obtain ⟨d, hd⟩ := B.plan
  refine ⟨d, hd (inr (Strip.origin b)) ?_⟩
  change b ∈ MulAction.stabilizer G (Strip.origin b)
  rw [MulAction.stabilizer_quotient]
  exact Subgroup.mem_zpowers _

end Double
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
