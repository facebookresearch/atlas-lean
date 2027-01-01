/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.GroupTheory.FreeGroup.Reduce
public import Mathlib.Analysis.Normed.Group.Basic
public import MathlibExt.GroupTheory.MinimumConditionCountable.OrbitGeometry
public import MathlibExt.GroupTheory.MinimumConditionCountable.Extensions
public import MathlibExt.GroupTheory.FreeGroupHyperbolic

/-!
# Group actions at the successive stages of the construction

Marked group actions and operations on quotients of the free product with an infinite cyclic group.
-/

/-! ## Geometric stages for successive quotients -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {G I H K : Type} [Group G] [Group H] [Group K]

/-- Off the base orbit every nontrivial stabilizer is cyclic of odd prime order. -/
@[expose] public def PrimeStabs (G : Type) [Group G] [MulAction G I] (p : I) : Prop :=
  ∀ y : I, (¬ ∃ g : G, g • p = y) → ∀ k : G, k • y = y → k ≠ 1 →
    (∃ n : ℕ, Odd n ∧ k ^ n = 1) ∧ ∀ u : G, u • y = y → u ∈ Subgroup.zpowers k

/-- A marked hyperbolic action with free pairs, prescribed stabilizers and fixed torsion. -/
public structure Picture (f : H →* G) (t : G) where
  /-- The vertex set. -/
  I : Type
  /-- The group action on vertices. -/
  action : MulAction G I
  /-- The distinguished base vertex. -/
  p : I
  /-- The integer distance between two vertices. -/
  D : I → I → ℕ
  /-- Distance is zero exactly for equal vertices. -/
  zero : ∀ x y, D x y = 0 ↔ x = y
  /-- The distance is symmetric. -/
  symm : ∀ x y, D x y = D y x
  /-- The distance satisfies the triangle inequality. -/
  tri : ∀ x y z, D x z ≤ D x y + D y z
  /-- The action preserves distance. -/
  move : ∀ (g : G) x y, D (g • x) (g • y) = D x y
  /-- Each pair admits a walk of steps of size at most one with length their distance. -/
  walk : ∀ x y, ∃ v : ℕ → I, v 0 = x ∧ v (D x y) = y ∧
    ∀ i < D x y, D (v i) (v (i + 1)) ≤ 1
  /-- The metric satisfies the four-point inequality for some constant. -/
  hyp : ∃ δ, FourPoint D δ
  /-- The ordered edges have finitely many orbits. -/
  edges : EdgeFinite G D
  /-- The action is fine at the base vertex. -/
  fine : FineAt G D p
  /-- Only the identity fixes two distinct vertices. -/
  free : FreePairs G I
  /-- Every element of finite order fixes some vertex. -/
  torsion : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x
  /-- The base homomorphism is injective. -/
  inj : Function.Injective f
  /-- The image of the base group equals the stabilizer of the base vertex. -/
  base : MulAction.stabilizer G p = f.range
  /-- The marked element moves the base vertex by one edge. -/
  mark : D p (t • p) = 1
  /-- Off the base orbit, nontrivial stabilizers have odd prime order. -/
  small : PrimeStabs G p

attribute [instance] Picture.action

variable {f : H →* G} {t : G}

/-- The conjugate of a point stabilizer stabilizes the corresponding translate, and conversely. -/
public theorem moves {G I : Type} [Group G] [MulAction G I] {p : I} {a g : G} :
    a ∈ cj g (MulAction.stabilizer G p) ↔ a • (g • p) = g • p := by
  rw [mem_cj, MulAction.mem_stabilizer_iff, mul_smul, mul_smul, inv_smul_eq_iff]

/-- If the base group of a picture has no involutions, neither does the acting group. -/
public theorem Picture.odd (d : Picture f t) (ho : NoInv H) : NoInv G := by
  intro a ha
  obtain ⟨y, hy⟩ := d.torsion a (isOfFinOrder_iff_pow_eq_one.mpr ⟨2, by decide, ha⟩)
  by_cases h : ∃ g : G, g • d.p = y
  · obtain ⟨g, rfl⟩ := h
    have he := moves.mpr hy
    rw [d.base] at he
    obtain ⟨_, ⟨b, rfl⟩, rfl⟩ := he
    let e := (MulAut.conj g).toMonoidHom.comp f
    have hi : Function.Injective e := (MulAut.conj g).injective.comp d.inj
    exact (congrArg e (ho b (hi (by rw [map_pow, map_one]; exact ha)))).trans (map_one e)
  by_contra hn
  obtain ⟨_, ⟨n, rfl⟩, he⟩ := (d.small y h a hy hn).1
  rw [pow_succ, pow_mul, ha, one_pow, one_mul] at he
  exact hn he

private theorem Picture.protected (d : Picture f t) (ho : NoInv H) : Protected f t := by
  refine ⟨d.inj, ?_, d.odd ho, ?_⟩
  · intro hm
    rw [← d.base, MulAction.mem_stabilizer_iff] at hm
    have he := d.mark
    rw [hm, (d.zero _ _).mpr rfl] at he
    contradiction
  · intro g a b ha h
    have ha' : f a ∈ MulAction.stabilizer G d.p := by rw [d.base]; exact ⟨a, rfl⟩
    have hb' : f b ∈ MulAction.stabilizer G d.p := by rw [d.base]; exact ⟨b, rfl⟩
    have h1 : f b • (g • d.p) = g • d.p := by
      rw [← h, mul_smul, inv_smul_smul, mul_smul, MulAction.mem_stabilizer_iff.mp ha']
    rw [← d.base, MulAction.mem_stabilizer_iff]
    by_contra hn
    have h2 := d.free (f b) _ _ hn h1 (MulAction.mem_stabilizer_iff.mp hb')
    apply ha
    apply d.inj
    rw [map_one]
    simpa [mul_assoc] using congrArg (fun z => g⁻¹ * z * g) (h.trans h2)

private theorem Picture.isolated (d : Picture f t) : Isolated f := by
  intro a ha hn g hg
  obtain ⟨y, hy⟩ := d.torsion a ha
  have hp : ¬∃ u : G, u • d.p = y := by
    rintro ⟨u, rfl⟩
    exact hn ⟨u, by rw [← d.base, moves]; exact hy⟩
  have he : a ≠ 1 := by rintro rfl; exact hn ⟨1, Subgroup.one_mem _⟩
  have eq : Subgroup.zpowers a = MulAction.stabilizer G y :=
    le_antisymm (Subgroup.zpowers_le.mpr hy) (fun u hu => (d.small y hp a hy he).2 u hu)
  rw [eq] at hg ⊢
  apply (Subgroup.eq_bot_iff_forall _).mpr
  rintro u ⟨h1, h2⟩
  exact d.free u _ _ hg (moves.mp h2) h1

/-- Off the base orbit, stabilizers modulo rotations are trivial or cyclic of odd prime order. -/
@[expose] public def SmallAt [MulAction G I] (s : System G I) (p : I) : Prop :=
  ∀ y : I, (¬ ∃ g : G, g • p = y) → ∀ k : G, k • y = y → k ∉ s.rot y →
    (∃ n : ℕ, Odd n ∧ k ^ n ∈ s.rot y) ∧
      ∀ u : G, u • y = y → ∃ i : ℤ, u / (k ^ i) ∈ s.rot y

/-- A deep rotation system with a protected base vertex and small residual stabilizers. -/
public structure Plan (f : H →* G) (t : G) where
  /-- The vertex set. -/
  I : Type
  /-- The group action on vertices. -/
  action : MulAction G I
  /-- The distinguished base vertex. -/
  p : I
  /-- The equivariant system of rotations and projections. -/
  s : System G I
  /-- The integer metric compatible with large projections. -/
  L : s.Length
  /-- Each pair of vertices admits a geodesic. -/
  geo : L.Geodesic
  /-- The metric satisfies the four-point inequality for some constant. -/
  hyp : ∃ δ, FourPoint L.D δ
  /-- The ordered edges have finitely many orbits. -/
  edges : EdgeFinite G L.D
  /-- The projection distance at the base vertex is proper on its stabilizer. -/
  fine : s.ProperAngle p
  /-- Nonidentity rotations have projection greater than `256t` off their centres. -/
  deep : s.Deep
  /-- Only the identity fixes two distinct vertices. -/
  free : FreePairs G I
  /-- Every element of finite order fixes some vertex. -/
  torsion : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x
  /-- The base homomorphism is injective. -/
  inj : Function.Injective f
  /-- The image of the base group equals the stabilizer of the base vertex. -/
  base : MulAction.stabilizer G p = f.range
  /-- The marked element moves the base vertex by one edge. -/
  mark : L.D p (t • p) = 1
  /-- Off the base orbit, stabilizers modulo rotations are trivial or of odd prime order. -/
  small : SmallAt s p
  /-- The base vertex has trivial rotation subgroup. -/
  inactive : s.rot p = ⊥

attribute [instance] Plan.action

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Realizing a geometric stage from projection data -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Rotations.System

variable {G H K : Type} [Group G] [Group H] [Group K] {f : H →* G} {t : G}
  (d : Plan f t) {q : G →* K}

private theorem Plan.injective (hq : q.ker = d.s.kernel) : Function.Injective (q.comp f) := by
  intro a b he
  have h : f a / f b ∈ d.s.kernel := by
    rw [kernel_iff hq, map_div, div_eq_one]; exact he
  have hs : f a / f b ∈ MulAction.stabilizer G d.p := by
    rw [d.base]
    exact f.range.div_mem ⟨a, rfl⟩ ⟨b, rfl⟩
  have hm := (d.s.kernel_fixed d.p h).mp hs
  rw [d.inactive, Subgroup.mem_bot, div_eq_one] at hm
  exact d.inj hm

private theorem Plan.marked : d.L.dist d.p (t • d.p) = 1 := by
  apply le_antisymm ((d.L.dist_le _ _).trans_eq d.mark)
  apply Nat.pos_of_ne_zero
  intro h
  obtain ⟨g, hg, he⟩ := (d.L.dist_eq_zero _ _).mp h
  have hn : g ≠ 1 := by
    rintro rfl
    rw [one_smul] at he
    have hh := d.mark
    rw [(d.L.zero _ _).mpr he] at hh
    contradiction
  obtain ⟨p, h1, h2, ha⟩ := large d.inactive g hg hn
  rw [he] at h2 ha
  have ht := d.L.cut h1 h2 (lt_of_le_of_lt (by gcongr; norm_num) ha)
  rw [d.mark] at ht
  have hl := Nat.pos_of_ne_zero (mt (d.L.zero _ _).mp h1)
  have hr := Nat.pos_of_ne_zero (mt (d.L.zero _ _).mp h2.symm)
  omega

private theorem Plan.prime [MulAction K d.s.Space] (hq : q.ker = d.s.kernel)
    (onto : Function.Surjective q) (hd : d.s.Descends q) : PrimeStabs K (d.s.point d.p) := by
  intro z hz k hk hn
  obtain ⟨y, rfl⟩ := d.s.points z
  have hy : ¬∃ g : G, g • d.p = y := by
    rintro ⟨g, rfl⟩
    exact hz ⟨q g, hd _ _⟩
  have he := hd.stab hq onto y
  have lift (u : K) (hu : u • d.s.point y = d.s.point y) :
      ∃ w : G, w • y = y ∧ q w = u := by
    have hm : u ∈ MulAction.stabilizer K (d.s.point y) := hu
    rw [he] at hm
    exact hm
  obtain ⟨w, hw, rfl⟩ := lift k hk
  have hne : w ∉ d.s.rot y := fun h => hn ((kernel_iff hq).mp (d.s.rot_le (Set.mem_univ _) h))
  obtain ⟨⟨m, hm, hp⟩, hs⟩ := d.small y hy w hw hne
  refine ⟨⟨m, hm, ?_⟩, ?_⟩
  · rw [← map_pow]
    exact (kernel_iff hq).mp (d.s.rot_le (Set.mem_univ _) hp)
  · intro u hu
    obtain ⟨b, hb, rfl⟩ := lift u hu
    obtain ⟨i, hi⟩ := hs b hb
    have h := (kernel_iff hq).mp (d.s.rot_le (Set.mem_univ _) hi)
    rw [map_div, map_zpow, div_eq_one] at h
    exact Subgroup.mem_zpowers_iff.mpr ⟨i, h.symm⟩

private theorem Plan.realize (hq : q.ker = d.s.kernel) (onto : Function.Surjective q) :
    Nonempty (Picture (q.comp f) (q t)) := by
  have : Nonempty d.I := ⟨d.p⟩
  obtain ⟨act, hd⟩ := descend hq onto
  obtain ⟨δ, hδ⟩ := d.hyp
  refine ⟨⟨d.s.Space, act, d.s.point d.p, d.L.metric, d.L.metric_zero, d.L.metric_symm,
    d.L.metric_tri, d.L.metric_move hd onto, d.L.metric_walk d.geo, ⟨δ, d.L.metric_four hδ⟩,
    edge_orbits hd d.edges, descend_fine d.geo d.inactive d.fine hd hq onto,
    hd.free d.geo d.deep d.free hq onto, hd.torsion d.geo d.deep d.free hq onto d.torsion,
    d.injective hq, ?_, ?_, d.prime hq onto hd⟩⟩
  · rw [hd.stab hq onto, d.base, MonoidHom.range_comp]
  · rw [hd, d.L.project, d.marked]

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Relative embeddings via a sequence of rotation quotients -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open FreeExtension

variable {H : Type} [Group H]

/-- A picture for the induced embedding and generator in a marked quotient. -/
public abbrev View (s : Marked H) := Picture (s.q.comp (inc H)) (s.q (marker H))
/-- A rotation plan for the induced embedding and generator in a marked quotient. -/
public abbrev Move (s : Marked H) := Plan (s.q.comp (inc H)) (s.q (marker H))

/-- The marked quotients admitting a picture. -/
@[expose] public def geometric (H : Type) [Group H] : Set (Marked H) := {s | Nonempty (View s)}

/-- Some marked quotient admits a picture. -/
@[expose] public def Initial (H : Type) [Group H] := (geometric H).Nonempty

/-- In each picture, some move kills a positive power of any given infinite-order element. -/
@[expose] public def Powers (H : Type) [Group H] : Prop := ∀ s : Marked H, View s → ∀ x : s.G,
  ¬ IsOfFinOrder x → ∃ (d : Move s) (n : ℕ), 0 < n ∧ x ^ n ∈ d.s.kernel

/-- In each picture, if `x` has finite order, does not commute with `y` and lies in no common
conjugate of the image of `H` with `y`, and if `z ∉ ⟨x, y⟩`, then some move identifies `z` with an
element of `⟨x, y⟩`. -/
@[expose] public def Pairs (H : Type) [Group H] : Prop := ∀ s : Marked H, View s → ∀ x y z : s.G,
  IsOfFinOrder x → ¬ Commute x y →
  (¬ ∃ g, x ∈ cj g (s.q.comp (inc H)).range ∧ y ∈ cj g (s.q.comp (inc H)).range) →
    z ∉ Subgroup.closure ({x, y} : Set s.G) →
      ∃ (d : Move s) (w : s.G), w ∈ Subgroup.closure ({x, y} : Set s.G) ∧ z / w ∈ d.s.kernel

private abbrev out {s : Marked H} (d : Move s) := QuotientGroup.mk' d.s.kernel

private theorem contract {s : Marked H} (d : Move s) (ho : NoInv H) :
    ∃ u ∈ geometric H, s.q.ker ≤ u.q.ker ∧
      ∀ x y : Words H, out d (s.q x) = out d (s.q y) → u.q x = u.q y ∧
        (IsOfFinOrder (out d (s.q x)) → IsOfFinOrder (u.q x)) := by
  have hm := d.realize (QuotientGroup.ker_mk' d.s.kernel) (QuotientGroup.mk'_surjective _)
  obtain ⟨pic⟩ := hm
  let u : Marked H := ⟨_, inferInstance, (out d).comp s.q,
    (QuotientGroup.mk'_surjective _).comp s.onto, pic.protected ho⟩
  refine ⟨u, ⟨pic⟩, ?_, fun _ _ he => ⟨he, id⟩⟩
  intro x hx
  change out d (s.q x) = 1
  rw [MonoidHom.mem_ker.mp hx, map_one]

private theorem make_finite (ho : NoInv H) (hp : Powers H) (s : Marked H) (hs : s ∈ geometric H)
    (x : Words H) : ∃ u ∈ geometric H, s.q.ker ≤ u.q.ker ∧ IsOfFinOrder (u.q x) := by
  by_cases h : IsOfFinOrder (s.q x)
  · exact ⟨s, hs, le_rfl, h⟩
  obtain ⟨d, n, hn, he⟩ := hp s (Classical.choice hs) _ h
  obtain ⟨u, hu, hle, hmap⟩ := contract d ho
  refine ⟨u, hu, hle, (hmap x x rfl).2 ?_⟩
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, by
    rw [← map_pow]; exact (QuotientGroup.eq_one_iff _).mpr he⟩

private theorem force_member {s : Marked H} (ho : NoInv H) (d : Move s) {x y z : Words H} {w : s.G}
    (hw : w ∈ Subgroup.closure ({s.q x, s.q y} : Set s.G)) (he : s.q z / w ∈ d.s.kernel) :
    ∃ u ∈ geometric H, s.q.ker ≤ u.q.ker ∧
      ∀ M : Subgroup u.G, u.q x ∈ M → u.q y ∈ M → u.q z ∈ M := by
  obtain ⟨v, rfl⟩ := s.onto w
  obtain ⟨u, hu, hle, hmap⟩ := contract d ho
  have eq := (hmap z v (div_eq_one.mp (by
    rw [← map_div]; exact (QuotientGroup.eq_one_iff _).mpr he))).1
  refine ⟨u, hu, hle, ?_⟩
  intro M hx hy
  let f := s.q.liftOfSurjective (G₃ := u.G) s.onto ⟨u.q, hle⟩
  have hf : f.comp s.q = u.q := congrArg Subtype.val
    ((s.q.liftOfSurjective s.onto).symm_apply_apply
      (⟨u.q, hle⟩ : {g : Words H →* u.G // s.q.ker ≤ g.ker}))
  rw [eq, ← hf]
  rw [← hf] at hx hy
  have hsub : Subgroup.closure ({s.q x, s.q y} : Set s.G) ≤ M.comap f := by
    rw [Subgroup.closure_le]
    exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
  exact hsub hw

private theorem geometric_dense (ho : NoInv H) (hp : Powers H) (hb : Pairs H) :
    Dense (geometric H) := by
  intro s hs x y z
  obtain ⟨u, hu, hle, hf⟩ := make_finite ho hp s hs x
  by_cases hx : u.q x = 1
  · exact ⟨u, hu, hle, Or.inl hx⟩
  by_cases h : ∃ g, u.q x ∈ cj g (u.q.comp (inc H)).range ∧ u.q y ∈ cj g (u.q.comp (inc H)).range
  · exact ⟨u, hu, hle, Or.inr (Or.inl h)⟩
  have hpic : View u := Classical.choice hu
  by_cases hc : Commute (u.q x) (u.q y)
  · have h1 := (commute_case u.keep hpic.isolated hx (Or.inr hf) hc).resolve_left h
    exact ⟨u, hu, hle, Or.inr (Or.inr (Or.inl h1))⟩
  by_cases hz : u.q z ∈ Subgroup.closure ({u.q x, u.q y} : Set u.G)
  · refine ⟨u, hu, hle, Or.inr (Or.inr (Or.inr ?_))⟩
    intro M hx hy
    have hsub : Subgroup.closure ({u.q x, u.q y} : Set u.G) ≤ M := by
      rw [Subgroup.closure_le]
      exact Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    exact hsub hz
  obtain ⟨d, w, hw, he⟩ := hb u hpic _ _ _ hf hc h hz
  obtain ⟨v, hv, huv, ht⟩ := force_member ho d hw he
  exact ⟨v, hv, hle.trans huv, Or.inr (Or.inr (Or.inr ht))⟩

/-- If `H` is countable without involutions and `Initial H`, `Powers H` and `Pairs H` hold, then `H`
embeds, properly and malnormally, in a countable group without involutions whose proper subgroups
are finite cyclic or lie in a conjugate of the image of `H`. -/
public theorem relative_of_moves (hc : Countable H) (ho : NoInv H)
    (hi : Initial H) (hp : Powers H) (hb : Pairs H) :
    ∃ (K : Type) (_ : Group K) (f : H →* K), Countable K ∧ NoInv K ∧ Function.Injective f ∧
      ¬ Function.Surjective f ∧ (∀ g : K, g ∉ f.range → f.range ⊓ cj g f.range = ⊥) ∧
      ∀ M : Subgroup K, M ≠ ⊤ → (IsCyclic M ∧ Finite M) ∨ ∃ g : K, M ≤ cj g f.range := by
  have : Countable (Words H) := wordCountable
  exact monsterOfDense hi (geometric_dense ho hp hb)

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## The initial action on a free group with a basis indexed by the factor -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base

open SemidirectProduct FreeExtension Rotations.System

variable (H : Type) [Group H]

private def shift : H →* MulAut (FreeGroup H) where
  toFun h := FreeGroup.freeGroupCongr (Equiv.mulLeft h)
  map_one' := by
    apply MulEquiv.ext
    intro x
    change FreeGroup.map (Equiv.mulLeft (1 : H)) x = x
    simp
  map_mul' := by
    intro a b
    apply MulEquiv.ext
    intro x
    change FreeGroup.map (Equiv.mulLeft (a * b)) x =
      FreeGroup.map (Equiv.mulLeft a) (FreeGroup.map (Equiv.mulLeft b) x)
    rw [FreeGroup.map.comp]
    congr 2
    ext; simp

private abbrev Split := FreeGroup H ⋊[shift H] H

private abbrev j : H →* Split H := inr
private abbrev t : Split H := inl (FreeGroup.of 1)

private def encode : FreeGroup H →* Words H := FreeGroup.lift fun a =>
  inc H a * marker H * (inc H a)⁻¹

private theorem shift_of (a b : H) : shift H a (FreeGroup.of b) = FreeGroup.of (a * b) := rfl

private theorem encode_shift (a : H) : (encode H).comp (shift H a).toMonoidHom =
    (MulAut.conj (inc H a)).toMonoidHom.comp (encode H) := by
  ext b
  simp [shift_of, encode, mul_assoc]

private def unroll : Split H →* Words H := SemidirectProduct.lift (encode H)
    (inc H) (encode_shift H)

private def roll : Words H →* Split H := Monoid.CoprodI.lift fun b => match b with
  | false => j H
  | true => zpowersHom _ (t H)

private theorem roll_inc (a : H) : roll H (inc H a) = j H a := rfl

private theorem roll_marker : roll H (marker H) = t H := by
  change t H ^ (1 : ℤ) = _
  rw [zpow_one]

private theorem roll_unroll : (roll H).comp (unroll H) = MonoidHom.id _ := by
  apply SemidirectProduct.hom_ext
  · ext b : 1
    change roll H (unroll H (inl (FreeGroup.of b))) = inl (FreeGroup.of b)
    rw [unroll, SemidirectProduct.lift_inl, encode, FreeGroup.lift_apply_of, map_mul, map_mul,
      map_inv, roll_inc, roll_marker]
    simpa [t, j, shift_of] using (SemidirectProduct.inl_aut (φ := shift H) b
      (FreeGroup.of (1 : H))).symm
  · apply MonoidHom.ext
    intro b
    change roll H (unroll H (inr b)) = inr b
    rw [unroll, SemidirectProduct.lift_inr, roll_inc]

private theorem onto : Function.Surjective (roll H) :=
  fun g => ⟨unroll H g, DFunLike.congr_fun (roll_unroll H) g⟩

private instance splitAction : MulAction (Split H) (FreeGroup H) where
  smul g x := g.left * shift H g.right x
  one_smul x := by
    change (1 : FreeGroup H) * shift H 1 x = x
    simp
  mul_smul g h x := by
    change (g * h).left * shift H (g * h).right x =
      g.left * shift H g.right (h.left * shift H h.right x)
    simp [mul_assoc]

private theorem action_def (g : Split H) (x : FreeGroup H) :
    g • x = g.left * shift H g.right x := rfl

private theorem act_left (a b : FreeGroup H) : (inl a : Split H) • b = a * b := by simp [action_def]

private theorem act_right (a : H) (b : FreeGroup H) : j H a • b = shift H a b := by
  simp [j, action_def]

private theorem stab : MulAction.stabilizer (Split H) (1 : FreeGroup H) = (j H).range := by
  ext g
  rw [MulAction.mem_stabilizer_iff]
  constructor
  · intro hg
    have he : g.left = 1 := by simpa [action_def] using hg
    exact ⟨g.right, by simpa only [he, map_one, one_mul] using inl_left_mul_inr_right g⟩
  · rintro ⟨h, rfl⟩
    simp [act_right]

private theorem torsion (g : Split H) (hg : IsOfFinOrder g) : ∃ x : FreeGroup H, g • x = x := by
  obtain ⟨n, hn, he⟩ := hg.exists_pow_eq_one
  have ho : IsOfFinOrder (unroll H g) := isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← map_pow, he, map_one]⟩
  obtain ⟨u, _, ⟨a, rfl⟩, hu⟩ := parabolic H ho
  have h := congrArg (roll H) hu
  change roll H (u * inc H a * u⁻¹) = roll H (unroll H g) at h
  rw [map_mul, map_mul, map_inv, roll_inc,
    show roll H (unroll H g) = g from DFunLike.congr_fun (roll_unroll H) g] at h
  refine ⟨roll H u • (1 : FreeGroup H), ?_⟩
  rw [← h, mul_smul, inv_smul_smul, mul_smul, act_right, map_one]

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base

/-! ## The free word metric for the initial action -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base

open FreeGroup SemidirectProduct Rotations.System

variable {H : Type}

private abbrev alphabet (H : Type) : Group.Generators (FreeGroup H) H :=
  ⟨FreeGroup.of, FreeGroup.closure_range_of _⟩

private noncomputable def D (x y : FreeGroup H) := (alphabet H).wordLength (x⁻¹ * y)

private theorem zero (x y : FreeGroup H) : D x y = 0 ↔ x = y := by
  rw [D, Group.Generators.wordLength_eq_zero_iff, inv_mul_eq_one]

private theorem symm (x y : FreeGroup H) : D x y = D y x := by
  rw [D, D, ← (alphabet H).wordLength_inv (x⁻¹ * y), mul_inv_rev, inv_inv]

private theorem tri (x y z : FreeGroup H) : D x z ≤ D x y + D y z := by
  simpa only [D, mul_assoc, mul_inv_cancel_left] using
    (alphabet H).wordLength_mul_le (x⁻¹ * y) (y⁻¹ * z)

private theorem prod (w : List (H × Bool)) : (alphabet H).wordProd w = FreeGroup.mk w :=
  FreeGroup.lift_of_apply _

private theorem shift_short [Group H] (a : H) (x : FreeGroup H) :
    (alphabet H).wordLength (shift H a x) ≤ (alphabet H).wordLength x := by
  obtain ⟨w, hw, rfl⟩ := (alphabet H).exists_isGeodesic x
  rw [hw.eq]
  refine ((alphabet H).wordLength_le_iff _).mpr ⟨w.map (fun p => (a * p.1, p.2)), by simp, ?_⟩
  rw [prod, prod]
  rfl

private theorem move [Group H] (g : Split H) (x y : FreeGroup H) : D (g • x) (g • y) = D x y := by
  rw [D, action_def, action_def, mul_inv_rev, mul_assoc, inv_mul_cancel_left,
    ← _root_.map_inv, ← _root_.map_mul, D]
  exact le_antisymm (shift_short _ _) (by
    simpa using shift_short g.right⁻¹ (shift H g.right (x⁻¹ * y)))

private theorem step_length (x : FreeGroup H) (a : H) (b : Bool) :
    D x (x * FreeGroup.mk [(a, b)]) = 1 := by
  apply le_antisymm
  · rw [D, inv_mul_cancel_left, ← prod]
    exact (alphabet H).wordLength_wordProd_le _
  · classical
    apply Nat.pos_of_ne_zero
    intro h
    have he := (zero _ _).mp h
    have h1 : FreeGroup.mk [(a,b)] = 1 := mul_left_cancel (he.symm.trans (mul_one x).symm)
    have ht := toWord_eq_nil_iff.mpr h1
    rw [toWord_mk, reduce_singleton] at ht
    contradiction

private theorem step_iff {x y : FreeGroup H} :
    D x y = 1 ↔ ∃ a : H, ∃ b : Bool, x * mk [(a, b)] = y := by
  constructor
  · intro h
    obtain ⟨w, hw, he⟩ := (alphabet H).exists_isGeodesic (x⁻¹ * y)
    have h1 : w.length = 1 := hw.eq.symm.trans (he ▸ h)
    obtain ⟨⟨a,b⟩, rfl⟩ := List.length_eq_one_iff.mp h1
    rw [prod] at he
    exact ⟨a, b, by rw [he, mul_inv_cancel_left]⟩
  · rintro ⟨a,b,rfl⟩
    exact step_length _ _ _

private theorem walk (x y : FreeGroup H) : ∃ v : ℕ → FreeGroup H, v 0 = x ∧ v (D x y) = y ∧
    ∀ i < D x y, D (v i) (v (i + 1)) ≤ 1 := by
  obtain ⟨w, hw, he⟩ := (alphabet H).exists_isGeodesic (x⁻¹ * y)
  have h : D x y = w.length := by rw [D, ← he, hw.eq]
  rw [prod] at he
  rw [h]
  refine ⟨fun i => x * mk (w.take i), mul_one x, by simp [he], ?_⟩
  intro i hi
  dsimp only
  rw [List.take_add_one, List.getElem?_eq_getElem hi, Option.toList_some, ← FreeGroup.mul_mk,
    ← mul_assoc]
  exact (step_length _ w[i].1 w[i].2).le

private theorem fourPoint (H : Type) : FourPoint (D (H := H)) 0 := by
  let := (alphabet H).normedGroup
  have he (x y : FreeGroup H) : dist x y = (D x y : ℝ) := by
    rw [dist_eq_norm_inv_mul]
    rfl
  intro x y z w
  have hh := (HyperbolicGroupWanted.freeGroup_isDeltaHyperbolic_zero H).four_point w x y z
  simp only [Metric.gromovProduct_eq, he, sub_zero] at hh
  rw [symm w z] at hh
  rw [add_zero, symm y w]
  rcases min_le_iff.mp hh with h | h
  · apply le_max_of_le_left
    have hr : (D x z : ℝ) + D w y ≤ D x y + (D z w : ℝ) := by linarith
    exact_mod_cast hr
  · apply le_max_of_le_right
    have hr : (D x z : ℝ) + D w y ≤ D y z + (D w x : ℝ) := by linarith
    exact_mod_cast hr

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base

/-! ## The initial geometric stage -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base

open FreeGroup SemidirectProduct Rotations.System FreeExtension

variable {H : Type} [Group H]

private theorem shifted [DecidableEq H] (h : H) (x : FreeGroup H) :
    (shift H h x).toWord = x.toWord.map (fun p => (h * p.1, p.2)) := by
  let f (p : H × Bool) := (h * p.1, p.2)
  have hd : FreeGroup.IsReduced (x.toWord.map f) := by
    unfold FreeGroup.IsReduced
    rw [List.isChain_map]
    simpa only [f, mul_right_inj, FreeGroup.IsReduced] using (FreeGroup.isReduced_toWord (x := x))
  change (FreeGroup.map (fun a => h * a) x).toWord = _
  conv_lhs => rw [← FreeGroup.mk_toWord (x := x), FreeGroup.map.mk, FreeGroup.toWord_mk]
  exact hd.reduce_eq

private theorem no_shift [DecidableEq H] (h : H) (x : FreeGroup H) (hx : x ≠ 1)
    (hh : (shift H h x).toWord.head? = x.toWord.head?) : h = 1 := by
  rw [shifted] at hh
  cases he : x.toWord with
  | nil => exact absurd (FreeGroup.toWord_eq_nil_iff.mp he) hx
  | cons u l =>
    rw [he] at hh
    have hm : h * u.1 = u.1 := congrArg Prod.fst (Option.some.inj hh)
    exact mul_right_cancel (hm.trans (one_mul _).symm)

private theorem free (H : Type) [Group H] : FreePairs (Split H) (FreeGroup H) := by
  classical
  intro g x y hn hx hy
  rw [action_def] at hx hy
  have he : shift H g.right (x⁻¹ * y) = x⁻¹ * y := by
    rw [_root_.map_mul, _root_.map_inv]
    calc
      _ = (g.left * shift H g.right x)⁻¹ * (g.left * shift H g.right y) := by group
      _ = _ := by rw [hx, hy]
  have hg := no_shift g.right (x⁻¹ * y) (mt inv_mul_eq_one.mp hn) (by rw [he])
  have hf : g.left = 1 := by simpa [hg, mul_eq_right] using hx
  exact SemidirectProduct.ext hf hg

omit [Group H] in
private theorem step_head [DecidableEq H] {x y : FreeGroup H} (hx : x ≠ 1) (hy : y ≠ 1)
    (h : D x y = 1) : y.toWord.head? = x.toWord.head? := by
  obtain ⟨a,b,rfl⟩ := step_iff.mp h
  have h1 := mt FreeGroup.toWord_eq_nil_iff.mp hx
  have h2 := mt FreeGroup.toWord_eq_nil_iff.mp hy
  rw [FreeGroup.toWord_mul_mk_eq] at h2 ⊢
  cases he : x.toWord with
  | nil => exact (h1 he).elim
  | cons u l =>
    rw [he] at h2
    split <;> cases l <;> simp_all

omit [Group H] in
private theorem detour_head [DecidableEq H] {x y : FreeGroup H} {n : ℕ} (h : Detour D 1 x n y) :
    y ≠ 1 ∧ y.toWord.head? = x.toWord.head? := by
  induction h with
  | start hx => exact ⟨hx, rfl⟩
  | step _ hz he ih => exact ⟨hz, (step_head ih.1 hz he).trans ih.2⟩

private theorem fine (H : Type) [Group H] : FineAt (Split H) D (1 : FreeGroup H) := by
  classical
  intro x hx n
  apply (Set.finite_singleton (1 : Split H)).subset
  rintro g ⟨hg, hd⟩
  have h1 : g ∈ MulAction.stabilizer (Split H) (1 : FreeGroup H) := hg
  rw [stab] at h1
  obtain ⟨a, rfl⟩ := h1
  rw [act_right] at hd
  rw [no_shift a x hx (detour_head hd).2, _root_.map_one]
  rfl

private theorem edges (H : Type) [Group H] : EdgeFinite (Split H) (D (H := H)) := by
  let u (b : Bool) : FreeGroup H × FreeGroup H := (1, FreeGroup.mk [(1, b)])
  refine ⟨Set.range u, Set.finite_range u, ?_⟩
  intro x y h
  obtain ⟨a, b, rfl⟩ := step_iff.mp h
  refine ⟨u b, ⟨b, rfl⟩, inl x * j H a, ?_, ?_⟩
  · rw [mul_smul, act_right, act_left]
    simp [u]
  · rw [mul_smul, act_right, act_left]
    change x * FreeGroup.mk [(a * 1, b)] = _
    rw [mul_one]

/-- A group without involutions has an initial geometric stage. -/
public theorem initial (ho : NoInv H) : Initial H := by
  have ht : Picture (j H) (t H) := by
    refine ⟨FreeGroup H, splitAction H, 1, D, zero, symm, tri, move, walk, ⟨0, fourPoint H⟩,
      edges H, fine H, free H, torsion H, inr_injective, stab H, ?_, ?_⟩
    · rw [t, act_left, mul_one]
      simpa only [one_mul, FreeGroup.of] using step_length (1 : FreeGroup H) 1 true
    · intro y hy
      exact False.elim (hy ⟨inl y, by rw [act_left, mul_one]⟩)
  let s : Marked H := ⟨Split H, inferInstance, roll H, onto H, by
    rw [roll_marker]; exact ht.protected ho⟩
  refine ⟨s, ?_⟩
  change Nonempty (Picture ((roll H).comp (inc H)) (roll H (marker H)))
  rw [roll_marker]
  exact ⟨ht⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Base
