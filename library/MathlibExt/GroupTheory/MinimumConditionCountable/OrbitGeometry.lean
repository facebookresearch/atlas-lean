/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.ZMod.QuotientGroup
public import Mathlib.Algebra.Order.Ring.Star
public import MathlibExt.GroupTheory.MinimumConditionCountable.RotationKernel

/-!
# Geodesics, stabilizers and torsion in the orbit space

Distances, point stabilizers, torsion and bounded detours in rotation quotients.
-/

/-! ## Discrete geodesics and the position of a large projection -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} (L : s.Length)

/-- A shortest walk of `n` steps of size at most one joining `x` to `y`. -/
public structure Track (x y : I) (n : ℕ) (f : ℕ → I) : Prop where
  /-- The walk begins at `x`. -/
  start : f 0 = x
  /-- The walk ends at `y` at time `n`. -/
  finish : f n = y
  /-- The endpoints are at distance `n`. -/
  length : L.D x y = n
  /-- Each step up to time `n` has length at most one. -/
  step : ∀ i < n, L.D (f i) (f (i + 1)) ≤ 1

/-- Any two vertices admit a walk with as many steps as their distance. -/
@[expose] public def Geodesic := ∀ x y, ∃ f, L.Track x y (L.D x y) f

variable {L} {x y z p : I} {f : ℕ → I} {n i : ℕ}

private theorem Track.bounds (h : L.Track x y n f) (hi : i ≤ n) :
    L.D x (f i) = i ∧ L.D (f i) y = n - i := by
  have a : L.D x (f i) ≤ i := by
    induction i with
    | zero => exact ((L.zero _ _).mpr h.start.symm).le
    | succ i ih =>
      exact (L.tri _ (f i) _).trans (Nat.add_le_add (ih (by omega)) (h.step i hi))
  have b : L.D (f i) y ≤ n - i := by
    have aux (k : ℕ) (hk : k ≤ n) : L.D (f (n - k)) y ≤ k := by
      induction k with
      | zero => simpa using ((L.zero _ _).mpr h.finish).le
      | succ k ih =>
        have e : n - (k + 1) + 1 = n - k := by omega
        have h1 := h.step (n - (k + 1)) (by omega)
        rw [e] at h1
        exact (L.tri _ (f (n - k)) _).trans (by have := ih (by omega); omega)
    have t := aux (n - i) (by omega)
    rwa [Nat.sub_sub_self hi] at t
  have ht := L.tri x (f i) y
  rw [h.length] at ht
  omega

private theorem Track.where_of_cut (h : L.Track x y n f) (hx : x ≠ p) (hy : y ≠ p)
    (ha : 4 * s.t < s.d p x y) :
    0 < L.D x p ∧ L.D x p < n ∧ f (L.D x p) = p := by
  have hi := Nat.pos_of_ne_zero (mt (L.zero x p).mp hx)
  have hj := Nat.pos_of_ne_zero (mt (L.zero p y).mp hy.symm)
  have h2 : 2 * s.t < s.d p x y := lt_of_le_of_lt (by gcongr; norm_num) ha
  have hn := (L.cut hx hy h2).symm.trans h.length
  have hn' : L.D x p < n := by omega
  refine ⟨hi, hn', ?_⟩
  obtain ⟨he, he'⟩ := h.bounds hn'.le
  by_contra hne
  have hd := Nat.pos_of_ne_zero (mt (L.zero _ _).mp hne)
  have hL : s.d p x (f (L.D x p)) ≤ 2 * s.t := by
    by_contra! hu
    have := L.cut hx hne hu
    rw [L.symm p _] at this
    omega
  have hR : s.d p (f (L.D x p)) y ≤ 2 * s.t := by
    by_contra! hu
    have := L.cut hne hy hu
    omega
  exact ha.not_ge ((s.ax.triangle _ _ _ _ hx hne hy).trans
    ((add_le_add hL hR).trans (le_of_eq (by ring))))

private theorem Track.side (h : L.Track x y n f) (hx : x ≠ p) (hy : y ≠ p)
    (hi : 0 < i) (hin : i < n) (he : f i = p) :
    f (i - 1) ≠ p ∧ f (i + 1) ≠ p ∧
      s.d p x (f (i - 1)) ≤ 2 * s.t ∧ s.d p y (f (i + 1)) ≤ 2 * s.t := by
  obtain ⟨h1, h2⟩ := h.bounds hin.le
  rw [he] at h1 h2
  have hl := (h.bounds (i := i - 1) (by omega)).1
  have hr := (h.bounds (i := i + 1) hin).2
  have hl' : f (i - 1) ≠ p := by intro he'; rw [he'] at hl; omega
  have hr' : f (i + 1) ≠ p := by intro he'; rw [he'] at hr; omega
  refine ⟨hl', hr', ?_, ?_⟩
  · by_contra! ht
    have := L.cut hx hl' ht
    omega
  · by_contra! ht
    have := L.cut hy hr' ht
    rw [L.symm y _, L.symm y p] at this
    omega

private theorem Track.unique_of_cut (h : L.Track x y n f) {v : I} (hx : x ≠ p) (hy : y ≠ p)
    (hx' : x ≠ v) (hy' : y ≠ v) (ha : 4 * s.t < s.d p x y) (hb : 4 * s.t < s.d v x y)
    (he : L.D x p = L.D x v) : p = v := by
  have hp := (h.where_of_cut hx hy ha).2.2
  rw [he] at hp
  exact hp.symm.trans (h.where_of_cut hx' hy' hb).2.2

private def splice (f : ℕ → I) (i : ℕ) (r : G) (k : ℕ) : I := if k ≤ i then f k else r • f k

private theorem splice_right {r : G} (hr : r • f i = f i) {k : ℕ} (hk : i ≤ k) :
    splice f i r k = r • f k := by
  rcases hk.eq_or_lt with rfl | h
  · simp [splice, hr]
  · simp [splice, not_le.mpr h]

private theorem Track.splice_at (h : L.Track x y n f) (hin : i < n) (r : G) (hr : r • f i = f i)
    (hmin : n ≤ L.D x (r • y)) : L.Track x (r • y) n (splice f i r) := by
  obtain ⟨ha, hb⟩ := h.bounds hin.le
  refine ⟨by simp [splice, h.start], by rw [splice_right hr hin.le, h.finish], ?_, ?_⟩
  · have he := L.move r (f i) y
    rw [hr] at he
    have := L.tri x (f i) (r • y)
    omega
  · intro k hk
    by_cases hki : k < i
    · simpa only [splice, ite_eq_left hki.le, ite_eq_left (show k + 1 ≤ i from hki)] using
        h.step k hk
    rw [splice_right hr (by omega), splice_right hr (by omega), L.move]
    exact h.step k hk

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

/-! ## Shortest representatives with no removable large angle -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} {x y p : I} {r : G}

/- A pair has no projection larger than `20t` that a rotation can reduce to `11t`. -/
private def Reduced (s : System G I) (x y : I) : Prop :=
  ∀ p, x ≠ p → y ≠ p → ∀ r ∈ s.rot p, s.d p x (r • y) ≤ 11 * s.t → s.d p x y ≤ 20 * s.t

private theorem Reduced.symm (h : s.Reduced x y) : s.Reduced y x := by
  intro p hy hx r hr he
  rw [s.ax.symmetry _ _ _ hy hx]
  apply h p hx hy r⁻¹ ((s.rot p).inv_mem hr)
  have heq := s.equiv r p x (r⁻¹ • y)
  have hne : r • x ≠ p := fun e => hx (smul_left_cancel r (e.trans (s.fix p r hr).symm))
  rw [s.fix p r hr, smul_inv_smul, s.ax.symmetry _ _ _ hne hy] at heq
  exact heq.ge.trans he

private theorem Reduced.move (h : s.Reduced x y) (g : G) : s.Reduced (g • x) (g • y) := by
  intro q hx hy r hr he
  let p := g⁻¹ • q
  have h1 : g • p = q := smul_inv_smul g q
  have h2 : g⁻¹ * r * g ∈ s.rot p := by simpa [p] using s.conj g⁻¹ q r hr
  have he' : s.d p x ((g⁻¹ * r * g) • y) ≤ 11 * s.t := by
    rwa [← s.equiv g, h1, ← mul_smul, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul, mul_smul]
  have hh := h p (fun e => hx (by rw [e, h1])) (fun e => hy (by rw [e, h1])) _ h2 he'
  rwa [← s.equiv g, h1] at hh

namespace Length

variable {f : ℕ → I} {n i : ℕ} {L : s.Length}

private noncomputable def turns (s : System G I) (n : ℕ) (f : ℕ → I) : Finset ℕ := by
  classical
  exact (Finset.Ioo 0 n).filter fun j => 16 * s.t < s.d (f j) (f (j - 1)) (f (j + 1))

private theorem turn_iff : i ∈ turns s n f ↔
    (0 < i ∧ i < n) ∧ 16 * s.t < s.d (f i) (f (i - 1)) (f (i + 1)) := by
  simp [turns]

private theorem other_turn (hr : r • f i = f i) {k : ℕ} (hk : k ≠ i) :
    k ∈ turns s n (splice f i r) ↔ k ∈ turns s n f := by
  rw [turn_iff, turn_iff]
  rcases lt_or_gt_of_ne hk with h | h
  · simp only [splice, ite_eq_left h.le, ite_eq_left (show k - 1 ≤ i by omega),
      ite_eq_left (show k + 1 ≤ i by omega)]
  · rw [splice_right hr h.le, splice_right hr (show i ≤ k - 1 by omega),
      splice_right hr (show i ≤ k + 1 by omega), s.equiv]

private theorem Track.has_turn (h : L.Track x y n f) (hx : x ≠ p) (hy : y ≠ p)
    (hi : 0 < i) (hin : i < n) (he : f i = p) (hd : 20 * s.t < s.d p x y) :
    i ∈ turns s n f := by
  obtain ⟨hl, hr, h1, h2⟩ := h.side hx hy hi hin he
  refine turn_iff.mpr ⟨⟨hi, hin⟩, ?_⟩
  rw [he]
  by_contra! hn
  apply hd.not_ge
  rw [s.ax.symmetry _ _ _ hy hr] at h2
  have ht := (s.ax.triangle _ _ _ _ hl hr hy).trans (add_le_add hn h2)
  exact (s.ax.triangle _ _ _ _ hx hl hy).trans
    ((add_le_add h1 ht).trans (le_of_eq (by ring)))

private theorem Track.no_turn (h : L.Track x y n f) (hx : x ≠ p) (hy : y ≠ p)
    (hi : 0 < i) (hin : i < n) (he : f i = p) (hd : s.d p x y ≤ 11 * s.t) :
    i ∉ turns s n f := by
  obtain ⟨hl, hr, h1, h2⟩ := h.side hx hy hi hin he
  intro hc
  have ha := (turn_iff.mp hc).2
  rw [he] at ha
  apply ha.not_ge
  rw [s.ax.symmetry _ _ _ hx hl] at h1
  have ht := (s.ax.triangle _ _ _ _ hx hy hr).trans (add_le_add hd h2)
  refine (s.ax.triangle _ _ _ _ hl hx hr).trans ((add_le_add h1 ht).trans ?_)
  calc
    _ = 15 * s.t := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem optimal (hg : L.Geodesic) (x y : I) :
    ∃ z, s.Same y z ∧ L.D x z = L.dist x y ∧ s.Reduced x z := by
  classical
  let n := L.dist x y
  let S := {k : ℕ | ∃ z, s.Same y z ∧ ∃ f, L.Track x z n f ∧ (turns s n f).card = k}
  have hne : S.Nonempty := by
    obtain ⟨g, hker, he⟩ := L.minimizer x y
    obtain ⟨f, hf⟩ := hg x (g • y)
    rw [he] at hf
    exact ⟨_, _, ⟨g, hker, rfl⟩, f, hf, rfl⟩
  obtain ⟨_, ⟨z, hz, f, hf, rfl⟩, hmin⟩ := (wellFounded_lt (α := ℕ)).has_min S hne
  refine ⟨z, hz, hf.length, ?_⟩
  intro p hxp hzp r hr hd
  by_contra! hbad
  have h4 : 4 * s.t < s.d p x z := lt_of_le_of_lt (by gcongr; norm_num) hbad
  let i := L.D x p
  obtain ⟨hi, hin, he⟩ := hf.where_of_cut hxp hzp h4
  have he' : r • f i = f i := by rw [show f i = p from he, s.fix p r hr]
  have hy' := hz.trans (show s.Same z (r • z) from
    ⟨r, s.rot_le (Set.mem_univ p) hr, rfl⟩)
  have hl : n ≤ L.D x (r • z) := (L.dist_congr (Same.refl s x) hy').le.trans (L.dist_le _ _)
  have hf' := hf.splice_at hin r he' hl
  have hni : r • z ≠ p := fun h => hzp (smul_left_cancel r (h.trans (s.fix p r hr).symm))
  have hmiss : i ∉ turns s n (splice f i r) :=
    hf'.no_turn hxp hni hi hin (by simp [splice, i, he]) hd
  have hm : turns s n (splice f i r) ⊂ turns s n f := by
    refine ⟨?_, fun h => hmiss (h (hf.has_turn hxp hzp hi hin he hbad))⟩
    intro k hk
    have hki : k ≠ i := by rintro rfl; contradiction
    exact (other_turn he' hki).mp hk
  exact hmin _ ⟨_, hy', _, hf', rfl⟩ (Finset.card_lt_card hm)

end Length
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Intersections of point stabilizers after quotienting by rotations -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} {x y z p : I} {r : G}

private def Wide (s : System G I) : Prop := ∀ p r, r ∈ s.rot p → r ≠ 1 →
  ∀ x, x ≠ p → 32 * s.t < s.d p x (r • x)

/-- Only the identity fixes two distinct points. -/
@[expose] public def FreePairs (G I : Type) [Group G] [MulAction G I] : Prop :=
  ∀ (g : G) (x y : I), x ≠ y → g • x = x → g • y = y → g = 1

private theorem Wide.large_side (hs : s.Wide) (hr : r ∈ s.rot p) (hn : r ≠ 1) (hx : x ≠ p)
    (hz : z ≠ p) (hd : s.d p x (r⁻¹ • z) ≤ 7 * s.t) : 24 * s.t < s.d p x z := by
  by_contra! h
  have he := (s.equiv r p x (r⁻¹ • z)).le.trans hd
  rw [s.fix _ _ hr, smul_inv_smul] at he
  have h1 : r • x ≠ p := fun h' => hx (smul_left_cancel r (h'.trans (s.fix p r hr).symm))
  rw [s.ax.symmetry _ _ _ h1 hz] at he
  apply (hs p r hr hn x hx).not_ge
  refine (s.ax.triangle _ _ _ _ hx hz h1).trans ((add_le_add h he).trans ?_)
  calc
    _ = 31 * s.t := by ring
    _ ≤ _ := by gcongr; norm_num

private theorem Wide.both (hs : s.Wide) (hr : r ∈ s.rot p) (hn : r ≠ 1) (hx : x ≠ p)
    (hy : y ≠ p) (hz : z ≠ p) (hd : s.d p x (r⁻¹ • z) ≤ 7 * s.t)
    (ha : s.Reduced x y) (hb : s.Reduced y z) :
    4 * s.t < s.d p x y ∧ 4 * s.t < s.d p y z := by
  have hlarge := hs.large_side hr hn hx hz hd
  have hi := (s.rot p).inv_mem hr
  have h1 : r⁻¹ • z ≠ p := fun he => hz (smul_left_cancel r⁻¹ (he.trans (s.fix p _ hi).symm))
  have h2 : r⁻¹ • y ≠ p := fun he => hy (smul_left_cancel r⁻¹ (he.trans (s.fix p _ hi).symm))
  constructor
  · by_contra! hl
    have h3 := hb p hy hz _ hi (by
      rw [s.ax.symmetry _ _ _ hx hy] at hl
      exact (s.ax.triangle _ _ _ _ hy hx h1).trans ((add_le_add hl hd).trans (le_of_eq (by ring))))
    exact hlarge.not_ge ((s.ax.triangle _ _ _ _ hx hy hz).trans
      ((add_le_add hl h3).trans (le_of_eq (by ring))))
  · by_contra! hl
    have hm := (s.equiv r⁻¹ p y z).le.trans hl
    rw [s.fix _ _ hi, s.ax.symmetry _ _ _ h2 h1] at hm
    have h3 := ha p hx hy _ hi ((s.ax.triangle _ _ _ _ hx h1 h2).trans
      ((add_le_add hd hm).trans (le_of_eq (by ring))))
    exact hlarge.not_ge ((s.ax.triangle _ _ _ _ hx hy hz).trans
      ((add_le_add h3 hl).trans (le_of_eq (by ring))))

variable {L : s.Length}

private theorem pull_angle (g : G) (p x y : I) : s.d (g⁻¹ • p) x y = s.d p (g • x) (g • y) := by
  simpa only [smul_inv_smul] using (s.equiv g (g⁻¹ • p) x y).symm

private theorem pull_distance (L : s.Length) (g : G) (x p : I) :
    L.D x (g⁻¹ • p) = L.D (g • x) p := by
  simpa only [smul_inv_smul] using (L.move g x (g⁻¹ • p)).symm

private theorem fixed_between (hl : L.Geodesic) (hfree : FreePairs G I) {a b : G}
    (hax : a • x = x) (hby : b • y = y) (hxp : x ≠ p) (hyp : a • y ≠ p)
    (hzp : (a * b) • x ≠ p) (h1 : 4 * s.t < s.d p x (a • y))
    (h2 : 4 * s.t < s.d p (a • y) ((a * b) • x)) : b = 1 := by
  have hky : (a * b) • y = a • y := by rw [mul_smul, hby]
  have hya : y ≠ a⁻¹ • p := fun e => hyp (by rw [e, smul_inv_smul])
  have hxa : x ≠ a⁻¹ • p := fun e => hxp (by rw [← hax, e, smul_inv_smul])
  have hyk : y ≠ (a * b)⁻¹ • p := fun e => hyp (by rw [← hky, e, smul_inv_smul])
  have hxk : x ≠ (a * b)⁻¹ • p := fun e => hzp (by rw [e, smul_inv_smul])
  obtain ⟨f, hf⟩ := hl y x
  have he : a⁻¹ • p = (a * b)⁻¹ • p := by
    apply hf.unique_of_cut hya hxa hyk hxk
    · rwa [pull_angle, hax, s.ax.symmetry _ _ _ hyp hxp]
    · rwa [pull_angle, hky]
    · rw [pull_distance, pull_distance, hky]
  apply hfree b y (a⁻¹ • p) hya hby
  rw [mul_inv_rev, mul_smul] at he
  exact (eq_inv_smul_iff.mp he)

private theorem fixed_pair (hl : L.Geodesic) (hs : s.Wide) (hfree : FreePairs G I)
    (hxy : x ≠ y) (hred : s.Reduced x y) {a b : G} (hax : a • x = x)
    (hby : b • y = y) (hab : a * b ∈ s.kernel) : a ∈ s.kernel := by
  let P (g : G) := g ∈ s.kernel → ∀ u v : G, u • x = x → v • y = y → u * v = g → u ∈ s.kernel
  have h0 : ∀ g ∈ s.rot x, P g := by
    rintro _ hg _ u v hu hv rfl
    have he := s.fix _ _ hg
    rw [mul_smul] at he
    have h1 := hfree v x y hxy (smul_left_cancel u (he.trans hu.symm)) hv
    rw [h1, mul_one] at hg
    exact s.rot_le (Set.mem_univ _) hg
  refine cross_induction h0 ?_ _ hab hab a b hax hby rfl
  intro g r p hr hn hx hg hd _ ih hrg u v hu hv he
  have hk : g ∈ s.kernel := by
    simpa only [inv_mul_cancel_left] using s.kernel.mul_mem
      (s.kernel.inv_mem (s.rot_le (Set.mem_univ _) hr)) hrg
  have h1 : (u * v) • x ≠ p := by
    rw [he, mul_smul]
    exact fun h => hg (smul_left_cancel r (h.trans (s.fix _ _ hr).symm))
  by_cases h : u • y = p
  · apply ih hk u (u⁻¹ * r⁻¹ * u * v) hu
    · rw [mul_smul, hv, mul_smul, h, mul_smul, s.fix p _ ((s.rot _).inv_mem hr), ← h,
        inv_smul_smul]
    · calc
        _ = r⁻¹ * (u * v) := by group
        _ = g := by rw [he, inv_mul_cancel_left]
  have hi : s.Reduced x (u • y) := by simpa only [hu] using hred.move u
  have hj : s.Reduced (u • y) ((u * v) • x) := by
    have hm := hred.symm.move (u * v)
    rwa [mul_smul u v y, hv] at hm
  have ht : s.d p x (r⁻¹ • (u * v) • x) ≤ 7 * s.t := by
    rwa [he, mul_smul, inv_smul_smul]
  obtain ⟨h2, h3⟩ := hs.both hr hn hx h h1 ht hi hj
  have hv1 := fixed_between hl hfree hu hv hx h h1 h2 h3
  rw [hv1, mul_one] at he
  rwa [he]

private theorem orbit_free (hl : L.Geodesic) (hs : s.Wide) (hfree : FreePairs G I)
    (hxy : ¬s.Same x y) {g : G} (hx : s.Same x (g • x)) (hy : s.Same y (g • y)) :
    g ∈ s.kernel := by
  obtain ⟨z, hz, -, hred⟩ := Length.optimal hl x y
  have hne : x ≠ z := fun he => hxy (he.symm ▸ hz.symm)
  obtain ⟨k, hk, he⟩ := hx
  let a := k⁻¹ * g
  have ha : a • x = x := by rw [show a = k⁻¹ * g from rfl, mul_smul, ← he, inv_smul_smul]
  have hs' : s.Same (g • y) (g • z) := by
    obtain ⟨u, hu, rfl⟩ := hz
    exact ⟨g * u * g⁻¹, s.kernel_normal.conj_mem u hu g,
      by rw [mul_smul, inv_smul_smul, mul_smul]⟩
  obtain ⟨u, hu, hf⟩ := (hz.symm.trans (hy.trans hs')).trans
    (show s.Same (g • z) (a • z) from ⟨k⁻¹, s.kernel.inv_mem hk, (mul_smul _ _ _).symm⟩)
  have hb : (a⁻¹ * u) • z = z := by rw [mul_smul, hf, inv_smul_smul]
  have hm := fixed_pair hl hs hfree hne hred ha hb (by rwa [mul_inv_cancel_left])
  simpa only [a, mul_inv_cancel_left] using s.kernel.mul_mem hk hm

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Directions from a vertex towards a kernel orbit -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} {p x y z : I}

private theorem Same.move (h : s.Same x y) (g : G) : s.Same (g • x) (g • y) := by
  obtain ⟨k, hk, rfl⟩ := h
  exact ⟨g * k * g⁻¹, s.kernel_normal.conj_mem k hk g,
    by rw [mul_smul, inv_smul_smul, mul_smul]⟩

private theorem Same.ne (h : ¬s.Same x y) : x ≠ y := by
  rintro rfl
  exact h (Same.refl s x)

private theorem Band.flip {k : ℝ≥0∞} {P : I → I → Prop} (h : s.Band k P) :
    s.Band k (fun a b => P b a) := by
  constructor
  · exact fun g hg a b => h.move g hg b a
  intro a b he p r hr hc
  have ht : s.Cut k p b a := by
    by_cases ha : a = p
    · exact Or.inr (Or.inl ha)
    by_cases hb : b = p
    · exact Or.inl hb
    refine Or.inr (Or.inr ?_)
    rw [s.ax.symmetry _ _ _ hb ha]
    exact (hc.resolve_left ha).resolve_left hb
  have h1 := h.turn b a he p r⁻¹ ((s.rot p).inv_mem hr) ht
  simpa only [smul_inv_smul] using h.move r (s.rot_le (Set.mem_univ p) hr) _ _ h1

namespace Length

variable {L : s.Length}

private def EdgeOrbit (s : System G I) (p x a b : I) : Prop := ∃ g ∈ s.kernel, g • p = a ∧ g • x = b

private theorem edge_band (h : L.D p x = 1) : s.Band (2 * s.t) (EdgeOrbit s p x) := by
  constructor
  · rintro g hg _ _ ⟨u, hu, rfl, rfl⟩
    exact ⟨g * u, s.kernel.mul_mem hg hu, mul_smul _ _ _, mul_smul _ _ _⟩
  · rintro _ _ ⟨u, hu, rfl, rfl⟩ q r hr hc
    by_cases hp : u • p = q
    · exact ⟨r * u, s.kernel.mul_mem (s.rot_le (Set.mem_univ _) hr) hu,
        by rw [mul_smul, hp, s.fix _ _ hr], mul_smul _ _ _⟩
    by_cases hx : u • x = q
    · exact ⟨u, hu, rfl, by rw [hx, s.fix _ _ hr]⟩
    have he := L.cut hp hx ((hc.resolve_left hp).resolve_left hx)
    rw [L.move, h] at he
    have h1 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp hp)
    have h2 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp (Ne.symm hx))
    omega

private theorem initial (hl : L.Geodesic) (hx : x ≠ p) :
    ∃ a, L.D p a = 1 ∧ L.D a x = L.D p x - 1 := by
  have hp := Nat.pos_of_ne_zero (mt (L.zero _ _).mp hx.symm)
  obtain ⟨f, hf⟩ := hl p x
  exact ⟨f 1, hf.bounds hp⟩

private theorem first_near {a : I} (hx : x ≠ p) (ha : L.D p a = 1) (he : L.D a x < L.D p x) :
    s.d p x a ≤ 2 * s.t := by
  have hne : a ≠ p := Ne.symm (mt (L.zero _ _).mpr (by omega))
  by_contra! h
  have := L.cut hx hne h
  rw [L.symm x a, L.symm x p] at this
  omega

private theorem directions (hl : L.Geodesic) (hx : x ≠ p) (hxy : s.Same x y)
    (h1 : L.D p x = L.dist p x) (h2 : L.D p y = L.dist p y) :
    ∃ r ∈ s.rot p, s.d p x (r • y) ≤ 8 * s.t := by
  obtain ⟨u, hu, rfl⟩ := hxy
  have hxy : s.Same x (u • x) := ⟨u, hu, rfl⟩
  have hlen : L.D p (u • x) = L.D p x := h2.trans
    ((L.dist_congr (Same.refl s p) hxy).symm.trans h1.symm)
  have hpos := Nat.pos_of_ne_zero (mt (L.zero p x).mp hx.symm)
  have hy : u • x ≠ p := Ne.symm (mt (L.zero _ _).mpr (by omega))
  obtain ⟨a, ha, ha'⟩ := initial hl hx
  obtain ⟨b, hb, hb'⟩ := initial hl hy
  let n := L.D p x - 1
  let P (a z : I) := L.D a z ≤ n ∧ s.Same x z
  have hP : s.Band (2 * s.t) P := (L.band n).atOrbit x
  have hbz := (edge_band hb).comp hP
  have haz := (edge_band ha).comp hP
  have hclose := haz.comp hbz.flip
  have ha1 : P a x := ⟨ha'.le, Same.refl s x⟩
  have hb1 : P b (u • x) := ⟨by unfold n; omega, hxy⟩
  have hb2 := hbz.move u⁻¹ (s.kernel.inv_mem hu) p (u • x)
    ⟨b, ⟨1, s.kernel.one_mem, one_smul _ _, one_smul _ _⟩, hb1⟩
  rw [inv_smul_smul] at hb2
  obtain ⟨z, ⟨_, ⟨r, hr, hpr, rfl⟩, ha2, hs⟩, _, ⟨v, hv, hpv, rfl⟩, hb3, -⟩ :=
    hclose.close (x := p) (le_of_eq (by ring)) (s.kernel.inv_mem hu)
      ⟨x, ⟨a, ⟨1, s.kernel.one_mem, one_smul _ _, one_smul _ _⟩, ha1⟩, hb2⟩
  have hle : L.D p x ≤ L.D p z := h1.le.trans
    ((L.dist_congr (Same.refl s p) hs).le.trans (L.dist_le p z))
  have hz : z ≠ p := Ne.symm (mt (L.zero _ _).mpr (by omega))
  have hra : L.D p (r • a) = 1 := by simpa only [hpr, ha] using (L.move r p a).trans ha
  have hvb : L.D p (v • b) = 1 := by simpa only [hpv, hb] using (L.move v p b).trans hb
  have hxr : r • x ≠ p := fun h => hx (smul_left_cancel r (h.trans hpr.symm))
  have hyv : v • u • x ≠ p := fun h => hy (smul_left_cancel v (h.trans hpv.symm))
  have hnr : r • a ≠ p := Ne.symm (mt (L.zero _ _).mpr (by omega))
  have hnv : v • b ≠ p := Ne.symm (mt (L.zero _ _).mpr (by omega))
  have h3 := first_near (L := L) hz hra (lt_of_le_of_lt ha2 (by unfold n; omega))
  have h4 := first_near (L := L) hz hvb (lt_of_le_of_lt hb3 (by unfold n; omega))
  have h5 := (s.equiv r p x a).le.trans (first_near hx ha (by omega : L.D a x < L.D p x))
  have h6 := (s.equiv v p (u • x) b).le.trans
    (first_near hy hb (by omega : L.D b (u • x) < L.D p (u • x)))
  rw [hpr] at h5
  rw [hpv] at h6
  rw [s.ax.symmetry _ _ _ hz hnr] at h3
  rw [s.ax.symmetry _ _ _ hyv hnv] at h6
  have h7 := (s.ax.triangle _ _ _ _ hxr hnr hz).trans (add_le_add h5 h3)
  have h8 := (s.ax.triangle _ _ _ _ hz hnv hyv).trans (add_le_add h4 h6)
  refine ⟨r⁻¹ * v, (s.rot _).mul_mem ((s.rot _).inv_mem ((s.kernel_fixed _ hr).mp hpr))
    ((s.kernel_fixed _ hv).mp hpv), ?_⟩
  rw [← s.equiv r, hpr, ← mul_smul, mul_inv_cancel_left]
  exact (s.ax.triangle _ _ _ _ hxr hz hyv).trans ((add_le_add h7 h8).trans (le_of_eq (by ring)))

end Length
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Coarse projected directions in the orbit space -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} (L : s.Length)

private def AtMin (p x a : I) := s.Same x a ∧ L.D p a = L.dist p x

private def Near (p x y : I) (c : ℝ≥0∞) :=
  ∃ a b, L.AtMin p x a ∧ L.AtMin p y b ∧ s.d p a b ≤ c

variable {L} {p q x y z a b : I} {c k : ℝ≥0∞}

private theorem atMin_exists (L : s.Length) (p x : I) : ∃ a, L.AtMin p x a := by
  obtain ⟨g, hg, he⟩ := L.minimizer p x
  exact ⟨_, ⟨g, hg, rfl⟩, he⟩

private theorem AtMin.eq (ha : L.AtMin p x a) : L.D p a = L.dist p a :=
  ha.2.trans (L.dist_congr (Same.refl s p) ha.1)

private theorem AtMin.ne (ha : L.AtMin p x a) (hx : ¬ s.Same p x) : a ≠ p := by
  intro h
  exact hx (by rw [h] at ha; exact ha.1.symm)

private theorem AtMin.of_le (ha : s.Same x a) (he : L.D p a ≤ L.dist p x) : L.AtMin p x a :=
  ⟨ha, le_antisymm he ((L.dist_congr (Same.refl s p) ha).le.trans (L.dist_le _ _))⟩

private theorem AtMin.rotate (ha : L.AtMin p x a) {r : G} (hr : r ∈ s.rot p) :
    L.AtMin p x (r • a) := by
  refine ⟨ha.1.trans ⟨r, s.rot_le (Set.mem_univ _) hr, rfl⟩, ?_⟩
  have he := (L.move r p a).trans ha.2
  rwa [s.fix p r hr] at he

private theorem AtMin.move (ha : L.AtMin p x a) (g : G) : L.AtMin (g • p) (g • x) (g • a) :=
  ⟨ha.1.move _, by rw [L.move, L.dist_move, ha.2]⟩

private theorem AtMin.align (ha : L.AtMin p x a) (hb : L.AtMin p x b)
    (hl : L.Geodesic) (hx : ¬ s.Same p x) : ∃ r ∈ s.rot p, s.d p a (r • b) ≤ 8 * s.t :=
  directions hl (ha.ne hx) (ha.1.symm.trans hb.1) ha.eq hb.eq

private theorem Near.symm (h : L.Near p x y c) (hx : ¬ s.Same p x) (hy : ¬ s.Same p y) :
    L.Near p y x c := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨b, a, hb, ha, by rwa [s.ax.symmetry _ _ _ (hb.ne hy) (ha.ne hx)]⟩

private theorem Near.move (h : L.Near p x y c) (g : G) : L.Near (g • p) (g • x) (g • y) c := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  exact ⟨_, _, ha.move g, hb.move g, by rwa [s.equiv]⟩

private theorem Near.replace (h : L.Near p x y c) (hp : s.Same p q) : L.Near q x y c := by
  obtain ⟨g, hg, rfl⟩ := hp
  obtain ⟨a, b, ha, hb, he⟩ := h.move g
  have hx : s.Same x (g • x) := ⟨g, hg, rfl⟩
  have hy : s.Same y (g • y) := ⟨g, hg, rfl⟩
  exact ⟨a, b, ⟨hx.trans ha.1, ha.2.trans (L.dist_congr (Same.refl _ _) hx.symm)⟩,
    ⟨hy.trans hb.1, hb.2.trans (L.dist_congr (Same.refl _ _) hy.symm)⟩, he⟩

private theorem Near.trans (h : L.Near p x y c) (h' : L.Near p y z k) (hl : L.Geodesic)
    (hx : ¬s.Same p x) (hy : ¬s.Same p y) (hz : ¬s.Same p z) :
    L.Near p x z (c + (8 * s.t + k)) := by
  obtain ⟨a, b, ha, hb, he⟩ := h
  obtain ⟨d, e, hd, hf, ht⟩ := h'
  obtain ⟨r, hr, hu⟩ := hb.align hd hl hy
  have hm := (s.equiv r p d e).le.trans ht
  rw [s.fix _ _ hr] at hm
  have h1 := (hf.rotate hr).ne hz
  have h2 := (s.ax.triangle _ _ _ _ (hb.ne hy) ((hd.rotate hr).ne hy) h1).trans (add_le_add hu hm)
  exact ⟨_, _, ha, hf.rotate hr, (s.ax.triangle _ _ _ _ (ha.ne hx) (hb.ne hy) h1).trans
    (add_le_add he h2)⟩

private theorem Near.align (h : L.Near p x y (16 * s.t)) (hl : L.Geodesic)
    (hx : ¬s.Same p x) (hy : ¬s.Same p y) (ha : L.AtMin p x a) (hb : L.AtMin p y b) :
    ∃ r ∈ s.rot p, s.d p a (r • b) ≤ 32 * s.t := by
  obtain ⟨u, v, hu, hv, he⟩ := h
  obtain ⟨g, hg, h1⟩ := ha.align hu hl hx
  obtain ⟨k, hk, h2⟩ := hv.align hb hl hy
  have h3 := (s.ax.triangle _ _ _ _ (hu.ne hx) (hv.ne hy) ((hb.rotate hk).ne hy)).trans
    (add_le_add he h2)
  have h4 := (s.equiv g p u (k • b)).le.trans h3
  rw [s.fix p g hg, ← mul_smul] at h4
  have h5 := (s.rot p).mul_mem hg hk
  exact ⟨_, h5, (s.ax.triangle _ _ _ _ (ha.ne hx) ((hu.rotate hg).ne hx)
    ((hb.rotate h5).ne hy)).trans ((add_le_add h1 h4).trans (le_of_eq (by ring)))⟩

private theorem far_chain (hx : ¬s.Same p x) (hpq : ¬s.Same p q) (hy : ¬s.Same q y)
    (h1 : ¬L.Near p x q (4 * s.t)) (h2 : ¬L.Near q p y (4 * s.t)) :
    L.dist p q + 2 ≤ L.dist x y := by
  obtain ⟨b, c, a, hb, hc, ha, hpb, hbc, hca, hap⟩ := L.quadrilateral p q y x
  rw [L.symm, L.dist_symm] at hap
  have hma := AtMin.of_le ha hap
  have hmb := AtMin.of_le hb hpb
  have hmp : L.AtMin b p p := ⟨Same.refl s p, by rw [L.symm, L.dist_symm, hmb.eq]⟩
  have hmc : L.AtMin b y c := AtMin.of_le hc (by
    rw [← L.dist_congr hb (Same.refl s y)]; exact hbc)
  have ap := hma.ne hx
  have bp := hmb.ne hpq
  have cb := hmc.ne (fun h => hy (hb.trans h))
  have hpa : 4 * s.t < s.d p a b := lt_of_not_ge fun h => h1 ⟨a, b, hma, hmb, h⟩
  have hqb : 4 * s.t < s.d b p c := lt_of_not_ge fun h =>
    h2 (Near.replace (show L.Near b p y (4 * s.t) from ⟨p, c, hmp, hmc, h⟩) hb.symm)
  have ca : c ≠ p := by
    rintro rfl
    exact hqb.not_ge ((s.ax.diagonal _ _ bp.symm).trans (by
      calc
        s.t = 1 * s.t := (one_mul _).symm
        _ ≤ _ := by gcongr; norm_num))
  have he : s.d p a c = s.d p a b := by
    have ht : s.t < s.d b c p := by
      rw [s.ax.symmetry _ _ _ cb bp.symm]
      exact lt_of_le_of_lt (by
        calc
          s.t = 1 * s.t := (one_mul _).symm
          _ ≤ 4 * s.t := by gcongr; norm_num) hqb
    rw [s.ax.symmetry _ _ _ ap ca, s.change_left cb bp.symm ap ht, s.ax.symmetry _ _ _ bp ap]
  have hpc := L.cut bp.symm cb (lt_of_le_of_lt (by gcongr; norm_num) hqb)
  have hac := L.cut ap ca (lt_of_le_of_lt (by gcongr; norm_num) (he.symm ▸ hpa))
  have ha1 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp ap)
  have hc1 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp cb.symm)
  rw [L.symm, L.dist_symm] at hca
  rw [hmb.2] at hpc
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

/-! ## Centres of bounded actions on rotation orbits -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} (L : s.Length)

private def BoundedAt (A : Subgroup G) (x : I) (n : ℕ) : Prop := ∀ g ∈ A, L.dist x (g • x) ≤ n

private def Focus (A : Subgroup G) (x : I) : Prop := ∃ n, L.BoundedAt A x n ∧
  ∀ y m, L.BoundedAt A y m → n ≤ m

variable {L} {A : Subgroup G} {x y p q : I} {n : ℕ}

private theorem focus_exists (h : L.BoundedAt A x n) : ∃ y, L.Focus A y := by
  obtain ⟨m, ⟨y, hy⟩, hm⟩ := (wellFounded_lt (α := ℕ)).has_min
    {m | ∃ z, L.BoundedAt A z m} ⟨n, x, h⟩
  exact ⟨y, m, hy, fun z k hk => le_of_not_gt (hm k ⟨z, hk⟩)⟩

private theorem BoundedAt.pair (h : L.BoundedAt A x n) {g k : G} (hg : g ∈ A) (hk : k ∈ A) :
    L.dist (g • x) (k • x) ≤ n := by
  rw [← L.dist_move g⁻¹, inv_smul_smul, ← mul_smul]
  exact h _ (A.mul_mem (A.inv_mem hg) hk)

private theorem far_endpoint (hl : L.Geodesic) (hpq : ¬s.Same p q)
    (hx : ¬s.Same p x) (hy : ¬s.Same p y) (h : ¬L.Near p x y (16 * s.t)) :
    (¬L.Near p x q (4 * s.t)) ∨ (¬L.Near p y q (4 * s.t)) := by
  by_contra! he
  apply h
  rw [show 16 * s.t = 4 * s.t + (8 * s.t + 4 * s.t) by ring]
  exact he.1.trans (he.2.symm hy hpq) hl hx hpq hy

private theorem Focus.near (hf : L.Focus A x) (hl : L.Geodesic) {u v : G} (hu : u ∈ A) (hv : v ∈ A)
    (h1 : ¬s.Same p (u • x)) (h2 : ¬s.Same p (v • x)) :
    L.Near p (u • x) (v • x) (16 * s.t) := by
  by_contra h
  obtain ⟨n, hn, hm⟩ := hf
  have hpos : 0 < n := by
    by_contra! h0
    have he := (L.dist_eq_zero _ _).mp (Nat.eq_zero_of_le_zero ((hn.pair hu hv).trans h0))
    obtain ⟨z, hz⟩ := L.atMin_exists p (u • x)
    have hz' : L.AtMin p (v • x) z := ⟨he.symm.trans hz.1,
      hz.2.trans (L.dist_congr (Same.refl _ p) he)⟩
    exact h ⟨z, z, hz, hz', (s.ax.diagonal _ _ (hz.ne h1)).trans (by
      calc
        s.t = 1 * s.t := (one_mul _).symm
        _ ≤ _ := by gcongr; norm_num)⟩
  suffices L.BoundedAt A p (n - 1) from (Nat.not_le_of_lt (Nat.sub_lt hpos (by decide)))
    (hm p _ this)
  intro g hg
  by_cases he : s.Same p (g • p)
  · rw [(L.dist_eq_zero _ _).mpr he]; exact Nat.zero_le _
  have hfar (q : I) (hpq : ¬s.Same p q) :
      ∃ a ∈ A, ¬s.Same p (a • x) ∧ ¬L.Near p (a • x) q (4 * s.t) := by
    rcases far_endpoint hl hpq h1 h2 h with h' | h'
    · exact ⟨u, hu, h1, h'⟩
    · exact ⟨v, hv, h2, h'⟩
  obtain ⟨a, ha, hap, ha'⟩ := hfar _ he
  have hn' : ¬s.Same p (g⁻¹ • p) := fun h' => he (by simpa using (h'.move g).symm)
  obtain ⟨b, hb, hbp, hb'⟩ := hfar _ hn'
  have hc : ¬s.Same (g • p) (g • b • x) := fun he' => hbp (by simpa using he'.move g⁻¹)
  have hd : ¬L.Near (g • p) p (g • b • x) (4 * s.t) := by
    intro hh
    have ht : L.Near p (g⁻¹ • p) (b • x) (4 * s.t) := by simpa using hh.move g⁻¹
    exact hb' (ht.symm hn' hbp)
  have ht := far_chain hap he hc ha' hd
  rw [← mul_smul] at ht
  have hl' := ht.trans (hn.pair ha (A.mul_mem hg hb))
  omega

private theorem Focus.align (hf : L.Focus A x) (hl : L.Geodesic) {u v : G} (hu : u ∈ A) (hv : v ∈ A)
    (h1 : ¬s.Same p (u • x)) (h2 : ¬s.Same p (v • x))
    (h3 : L.D p (u • x) = L.dist p (u • x)) (h4 : L.D p (v • x) = L.dist p (v • x)) :
    ∃ r ∈ s.rot p, s.d p (u • x) (r • v • x) ≤ 32 * s.t :=
  (hf.near hl hu hv h1 h2).align hl h1 h2 ⟨Same.refl _ _, h3⟩ ⟨Same.refl _ _, h4⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System.Length

/-! ## Large rotations and representatives of bounded orbits -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I}

/-- Every nonidentity rotation gives projection greater than `256t` off its centre. -/
@[expose] public def Deep (s : System G I) : Prop := ∀ p r, r ∈ s.rot p → r ≠ 1 →
  ∀ x, x ≠ p → 256 * s.t < s.d p x (r • x)

private theorem Deep.wide (h : s.Deep) : s.Wide := fun p r hr he x hx =>
  lt_of_le_of_lt (by gcongr; norm_num) (h p r hr he x hx)

private noncomputable def amplify (h : s.Deep) : System G I where
  d := s.d
  t := 4 * s.t
  rot := s.rot
  equiv := s.equiv
  conj := s.conj
  fix := s.fix
  ax := by
    have ht : s.t ≤ 4 * s.t := by
      calc
        s.t = 1 * s.t := (one_mul _).symm
        _ ≤ _ := by gcongr; norm_num
    exact ⟨s.ax.symmetry, s.ax.triangle, fun p x y hx hy hne hd =>
      s.ax.strong p x y hx hy hne (ht.trans_lt hd),
      fun p x hx => (s.ax.diagonal p x hx).trans ht,
      fun x y => (s.ax.finite x y).subset fun _ hh => ⟨hh.1, hh.2.1, ht.trans_lt hh.2.2⟩⟩
  angle := fun p r hr hn x hx => lt_of_le_of_lt (by
    calc
      _ = 64 * s.t := by ring
      _ ≤ _ := by gcongr; norm_num) (h p r hr hn x hx)

private def Length.amplified (L : s.Length) (h : s.Deep) : (amplify h).Length where
  D := L.D
  zero := L.zero
  symm := L.symm
  tri := L.tri
  move := L.move
  cut := by
    intro p x y hx hy hd
    apply L.cut hx hy
    change 2 * (4 * s.t) < s.d p x y at hd
    rw [← mul_assoc, show (2 * 4 : ℝ≥0∞) = 8 by norm_num] at hd
    exact lt_of_le_of_lt (by gcongr; norm_num) hd

variable {L : s.Length} {A : Subgroup G} {x y z p : I} {g : G}

private theorem Length.no_detour (h : L.D x y = L.dist x y) (he : L.D x y = L.D x p + L.D p y)
    (hp : x ≠ p) : ¬s.Same p x ∧ L.D p x = L.dist p x := by
  have h1 := L.dist_tri x p y
  have h2 := L.dist_le p y
  have h3 := L.dist_le x p
  have h4 : L.D x p = L.dist x p := by omega
  rw [L.symm p x, L.dist_symm p x]
  exact ⟨fun hx => hp ((L.zero _ _).mp (h4.trans ((L.dist_eq_zero _ _).mpr hx.symm))), h4⟩

private theorem Length.Focus.shortest (hf : L.Focus A x) (hl : L.Geodesic) (hs : s.Deep)
    (hA : s.kernel ≤ A) (hg : g ∈ A) :
    ∃ k ∈ s.kernel, L.D x ((k * g) • x) = L.dist x (g • x) ∧
      ∀ p, x ≠ p → (k * g) • x ≠ p → s.d p x ((k * g) • x) ≤ 80 * s.t := by
  have hg' : (L.amplified hs).Geodesic := fun a b => by
    obtain ⟨f, h⟩ := hl a b
    exact ⟨f, h.start, h.finish, h.length, h.step⟩
  obtain ⟨_, ⟨k, hk, rfl⟩, hD, hr⟩ := Length.optimal hg' x (g • x)
  change L.D x (k • g • x) = L.dist x (g • x) at hD
  refine ⟨k, hk, by rwa [mul_smul], ?_⟩
  intro p hx hy
  have h1 : L.D x ((k * g) • x) = L.dist x ((k * g) • x) := by
    rw [mul_smul, hD]
    exact L.dist_congr (Same.refl _ x) ⟨k, hk, rfl⟩
  by_contra! he
  have heq := L.cut hx hy (lt_of_le_of_lt (by gcongr; norm_num) he)
  obtain ⟨hp, hpx⟩ := L.no_detour h1 heq hx
  have h2 : L.D ((k * g) • x) x = L.dist ((k * g) • x) x := by
    rwa [L.symm, L.dist_symm]
  obtain ⟨hq, hpy⟩ := L.no_detour (p := p) h2 (by
    rw [L.symm _ x, heq, L.symm x p, L.symm p ((k * g) • x), add_comm]) hy
  have hnear := hf.near hl A.one_mem (A.mul_mem (hA hk) hg) (by simpa) hq
  rw [one_smul] at hnear
  obtain ⟨r, hr', hd⟩ := hnear.align hl hp hq ⟨Same.refl _ _, hpx⟩ ⟨Same.refl _ _, hpy⟩
  rw [mul_smul] at hy hd he
  apply he.not_ge
  have hsmall : s.d p x (r • k • g • x) ≤ 11 * (4 * s.t) := by
    rw [← mul_assoc, show (11 * 4 : ℝ≥0∞) = 44 by norm_num]
    exact hd.trans (by gcongr; norm_num)
  exact (hr p hx hy r hr' hsmall).trans (le_of_eq (show 20 * (4 * s.t) = 80 * s.t by ring))

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## A choice of direction at every centre and its displacement under products -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I : Type} [Group G] [MulAction G I] {s : System G I} {x y p : I} {u v : G}

/- Use the first point to specify a direction at each centre except itself. -/
private noncomputable def frame (x y p : I) : I := by
  classical
  exact if x = p then y else x

private theorem frame_self (x y : I) : frame x y x = y := by simp [frame]

private theorem frame_other (h : x ≠ p) (y : I) : frame x y p = x := by simp [frame, h]

private theorem frame_ne (h : x ≠ y) (p : I) : frame x y p ≠ p := by
  by_cases he : x = p
  · subst p; rwa [frame_self, ne_comm]
  · rwa [frame_other he]

private theorem frame_move (g : G) (x y p : I) : frame (g • x) (g • y)
    (g • p) = g • frame x y p := by
  by_cases h : x = p
  · subst p; simp only [frame_self]
  rw [frame_other (fun e => h (smul_left_cancel g e)), frame_other h]

/- All projection distances between the given frame and its translate are bounded. -/
private def Short (s : System G I) (x y : I) (g : G) (n : ℕ) : Prop :=
  ∀ p, s.d p (frame x y p) (frame (g • x) (g • y) p) ≤ n * s.t

private theorem short_one (s : System G I) (h : x ≠ y) : s.Short x y 1 80 := by
  intro p
  rw [one_smul, one_smul]
  refine (s.ax.diagonal _ _ (frame_ne h p)).trans ?_
  calc
    _ = 1 * s.t := (one_mul _).symm
    _ ≤ _ := by gcongr; norm_num

variable {m n : ℕ}

private theorem Short.inv (h : s.Short x y u m) (hne : x ≠ y) : s.Short x y u⁻¹ m := by
  intro p
  have h1 : u⁻¹ • x ≠ u⁻¹ • y := fun e => hne (smul_left_cancel _ e)
  rw [s.ax.symmetry _ _ _ (frame_ne hne _) (frame_ne h1 _), ← s.equiv u,
    ← frame_move, ← frame_move, smul_inv_smul, smul_inv_smul]
  exact h _

private theorem Short.mul (h : s.Short x y u m) (k : s.Short x y v n) (hne : x ≠ y) :
    s.Short x y (u * v) (m + n) := by
  intro p
  have h1 : u • x ≠ u • y := fun e => hne (smul_left_cancel _ e)
  have h2 : (u * v) • x ≠ (u * v) • y := fun e => hne (smul_left_cancel _ e)
  have hk := (s.equiv u (u⁻¹ • p) _ _).le.trans (k (u⁻¹ • p))
  rw [← frame_move, ← frame_move, smul_inv_smul, ← mul_smul, ← mul_smul] at hk
  rw [Nat.cast_add, add_mul]
  exact (s.ax.triangle _ _ _ _ (frame_ne hne _) (frame_ne h1 _) (frame_ne h2 _)).trans
    (add_le_add (h p) hk)

private theorem Short.trivial (h : s.Short x y u n) (hn : n ≤ 240) (hs : s.Deep) (hne : x ≠ y)
    (hu : u ∈ s.kernel) : u = 1 := by
  let P (g : G) := s.Short x y g n → g = 1
  have h0 : ∀ g ∈ s.rot x, P g := by
    intro g hg hsh
    by_contra he
    have hh : s.d x (frame x y x) (frame (g • x) (g • y) x) ≤ n * s.t := hsh x
    rw [s.fix _ _ hg, frame_self, frame_self] at hh
    exact (hs x g hg he y hne.symm).not_ge
      (hh.trans (by gcongr; exact_mod_cast (show n ≤ 256 by omega)))
  refine cross_induction h0 ?_ u hu h
  intro g r p hr he hx hg hd _ _ hsh
  have hz : (r * g) • x ≠ p := by
    rw [mul_smul]
    exact fun h => hg (smul_left_cancel r (h.trans (s.fix _ _ hr).symm))
  have ha := hsh p
  rw [frame_other hx, frame_other hz, mul_smul] at ha
  have hb := (s.equiv r p x (g • x)).le.trans hd
  rw [s.fix _ _ hr] at hb
  have hrx : r • x ≠ p := fun e => hx (smul_left_cancel r (e.trans (s.fix _ _ hr).symm))
  rw [mul_smul] at hz
  rw [s.ax.symmetry _ _ _ hrx hz] at hb
  apply False.elim
  apply (hs _ _ hr he _ hx).not_ge
  refine (s.ax.triangle _ _ _ _ hx hz hrx).trans ((add_le_add ha hb).trans ?_)
  rw [← add_mul]
  gcongr
  exact_mod_cast (show n + 7 ≤ 256 by omega)

private theorem short_of_sides (hx : x ≠ u • x)
    (hi : ∀ p, x ≠ p → u • x ≠ p → s.d p x (u • x) ≤ 80 * s.t)
    (h0 : s.d x y (u • x) ≤ 32 * s.t) (h1 : s.d x y (u⁻¹ • x) ≤ 32 * s.t)
    (hxy : x ≠ y) : s.Short x y u 80 := by
  intro p
  norm_num
  by_cases hp : p = x
  · subst p
    rw [frame_self, frame_other hx.symm]
    exact h0.trans (by gcongr; norm_num)
  rw [frame_other (Ne.symm hp)]
  by_cases hp' : p = u • x
  · subst p
    have hy : u • y ≠ u • x := fun e => hxy (smul_left_cancel u e.symm)
    have hh := (s.equiv u x y (u⁻¹ • x)).le.trans h1
    rw [smul_inv_smul, s.ax.symmetry _ _ _ hy hx] at hh
    rw [frame_self]
    exact hh.trans (by gcongr; norm_num)
  rw [frame_other (Ne.symm hp')]
  exact hi _ (Ne.symm hp) (Ne.symm hp')

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Lifting bounded subgroups acting freely on the orbits -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I K : Type} [Group G] [Group K] [MulAction G I] {s : System G I}
  {L : s.Length} {A : Subgroup G} {x : I} {u v : G} {q : G →* K}

private theorem Same.preimage (hq : q.ker = s.kernel) (he : q u = q v) (x : I) :
    s.Same (u • x) (v • x) := by
  refine ⟨v / u, ?_, by simp [div_eq_mul_inv, mul_smul]⟩
  rw [← hq, MonoidHom.mem_ker, map_div, he, div_self']

/-- A map with the prescribed kernel kills exactly the elements of the rotation kernel. -/
public theorem kernel_iff (hq : q.ker = s.kernel) {g : G} : g ∈ s.kernel ↔ q g = 1 := by
  rw [← hq, MonoidHom.mem_ker]

private theorem Length.Focus.frame_lift (hf : L.Focus A x) (hl : L.Geodesic) (hs : s.Deep)
    (hq : q.ker = s.kernel) (hA : s.kernel ≤ A) (hv : v ∈ A) (hv' : ¬s.Same x (v • x))
    (hDv : L.D x (v • x) = L.dist x (v • x)) (hu : u ∈ A) (hu' : ¬s.Same x (u • x)) :
    ∃ g, q g = q u ∧ s.Short x (v • x) g 80 := by
  obtain ⟨k, hk, hd, ht⟩ := hf.shortest hl hs hA hu
  let w := k * u
  have hw : w ∈ A := A.mul_mem (hA hk) hu
  have hqk := (kernel_iff hq).mp hk
  have eq : q w = q u := by simp [w, hqk]
  have hsame := Same.preimage hq eq x
  have hw' : ¬s.Same x (w • x) := fun h => hu' (h.trans hsame)
  have hi' : ¬s.Same x (w⁻¹ • x) := by
    intro h
    exact hw' (by simpa using (h.move w).symm)
  have hdw : L.D x (w • x) = L.dist x (w • x) :=
    hd.trans (L.dist_congr (Same.refl _ _) hsame.symm)
  have hdi : L.D x (w⁻¹ • x) = L.dist x (w⁻¹ • x) := by
    rwa [← L.move w, ← L.dist_move w, smul_inv_smul, L.symm, L.dist_symm]
  obtain ⟨r, hr, h0⟩ := hf.align hl hv hw hv' hw' hDv hdw
  obtain ⟨a, ha, h1⟩ := hf.align hl hv (A.inv_mem hw) hv' hi' hDv hdi
  let g := r * w * a⁻¹
  have hg : q g = q u := by
    have hqr := (kernel_iff hq).mp (s.rot_le (Set.mem_univ _) hr)
    have hqa := (kernel_iff hq).mp (s.rot_le (Set.mem_univ _) ha)
    simp [g, hqr, hqa, eq]
  have eg : g • x = r • w • x := by
    simp only [g, mul_smul, s.fix _ _ ((s.rot _).inv_mem ha)]
  have eg' : g⁻¹ • x = a • w⁻¹ • x := by simp [g, mul_smul, s.fix _ _ ((s.rot _).inv_mem hr)]
  have hn : x ≠ g • x := by
    intro h
    have he := Same.preimage hq hg x
    rw [← h] at he
    exact hu' he
  refine ⟨g, hg, short_of_sides hn ?_ (by rwa [eg]) (by rwa [eg']) (Same.ne hv')⟩
  intro p hp hgp
  have hxp : x ≠ r⁻¹ • p := by
    intro he
    exact hp ((s.fix _ _ hr).symm.trans (by rw [he, smul_inv_smul]))
  have hwp : w • x ≠ r⁻¹ • p := by
    intro he
    exact hgp (by rw [eg, he, smul_inv_smul])
  have h2 := (s.equiv r (r⁻¹ • p) x (w • x)).le.trans (ht _ hxp hwp)
  rwa [smul_inv_smul, s.fix _ _ hr, ← eg] at h2

private theorem short_section {B : Subgroup K} (hs : s.Deep) (hq : q.ker = s.kernel)
    {y : I} (hne : x ≠ y) (h : ∀ b : B, ∃ u, q u = b ∧ s.Short x y u 80) :
    ∃ f : B →* G, ∀ b, q (f b) = b := by
  choose f hf using h
  have hm (a b : B) : f (a * b) = f a * f b := by
    have he := ((hf (a * b)).2.mul (((hf a).2.mul (hf b).2 hne).inv hne) hne)
    apply mul_inv_eq_one.mp
    apply he.trivial (by decide) hs hne
    rw [kernel_iff hq, map_mul, map_inv, map_mul, (hf _).1, (hf _).1, (hf _).1,
      Subgroup.coe_mul, mul_inv_cancel]
  exact ⟨MonoidHom.mk' f hm, fun b => (hf b).1⟩

private theorem lift_free {B : Subgroup K} (hl : L.Geodesic) (hs : s.Deep) (hq : q.ker = s.kernel)
    (onto : Function.Surjective q) (hf : L.Focus (B.comap q) x)
    (hfree : ∀ g, q g ∈ B → s.Same x (g • x) → q g = 1)
    (hn : B ≠ ⊥) : ∃ f : B →* G, ∀ b, q (f b) = b := by
  have le : s.kernel ≤ B.comap q := by rw [← hq]; exact Subgroup.ker_le_comap _ _
  obtain ⟨b, hb, hb1⟩ : ∃ b ∈ B, b ≠ 1 := by
    by_contra! h
    exact hn ((Subgroup.eq_bot_iff_forall _).mpr h)
  obtain ⟨u, rfl⟩ := onto b
  have hu : ¬s.Same x (u • x) := fun h => hb1 (hfree u hb h)
  obtain ⟨k, hk, he⟩ := L.minimizer x (u • x)
  have hm : ¬s.Same x ((k * u) • x) := by
    rw [mul_smul]
    exact fun h => hu (h.trans (Same.symm ⟨k, hk, rfl⟩))
  have hd : L.D x ((k * u) • x) = L.dist x ((k * u) • x) := by
    rw [mul_smul, he]
    exact L.dist_congr (Same.refl _ _) ⟨k, hk, rfl⟩
  apply short_section hs hq (Same.ne hm)
  intro a
  obtain ⟨g, hg⟩ := onto a.val
  have hgb : q g ∈ B := hg.symm ▸ a.property
  rw [← hg]
  by_cases h : q g = 1
  · exact ⟨1, (map_one q).trans h.symm, short_one s (Same.ne hm)⟩
  exact hf.frame_lift hl hs hq le ((B.comap q).mul_mem (le hk) hb) hm hd hgb
    (fun he => h (hfree g hgb he))

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Finite order elements in rotation quotients -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set

variable {G I K : Type} [Group G] [Group K] [MulAction G I] {s : System G I}
  {L : s.Length} {q : G →* K} {g : G} {B : Subgroup K}

private theorem Length.finite_focus [Nonempty I] (L : s.Length) (hq : q.ker = s.kernel)
    (onto : Function.Surjective q) (B : Subgroup K) [Finite B] :
    ∃ x, L.Focus (B.comap q) x := by
  classical
  obtain ⟨x⟩ := ‹Nonempty I›
  let r := Function.surjInv onto
  obtain ⟨n, hn⟩ := (Set.finite_range (fun b : B => L.dist x (r b.val • x))).bddAbove
  apply focus_exists (x := x) (n := n)
  intro g hg
  have h : s.Same (g • x) (r (q g) • x) := Same.preimage hq (Function.surjInv_eq onto _).symm x
  rw [L.dist_congr (Same.refl _ _) h]
  exact hn ⟨⟨q g, hg⟩, rfl⟩

private theorem fixes_or_free (hl : L.Geodesic) (hs : s.Deep) (hp : FreePairs G I)
    (hq : q.ker = s.kernel) (h : ∀ x, ¬s.Same x (g • x)) (x : I) (v : G)
    (hv : q v ∈ Subgroup.zpowers (q g)) (hx : s.Same x (v • x)) : q v = 1 := by
  have he : q (g * v) = q (v * g) := by
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp hv
    rw [map_mul, map_mul, ← hk]
    exact ((Commute.refl _).zpow_right k).eq
  have hy := Same.preimage hq he x
  rw [mul_smul, mul_smul] at hy
  exact (kernel_iff hq).mp (orbit_free hl hs.wide hp (h x) hx ((hx.move g).trans hy))

/- If every torsion element of the original action fixes a point, every torsion element
of the quotient action fixes an orbit. No restriction on its order is needed. -/
private theorem finite_order_fixed [Nonempty I] (hl : L.Geodesic) (hs : s.Deep) (hp : FreePairs G I)
    (hq : q.ker = s.kernel) (onto : Function.Surjective q)
    (ht : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x)
    (hg : IsOfFinOrder (q g)) : ∃ x, s.Same x (g • x) := by
  by_contra! h
  let B := Subgroup.zpowers (q g)
  have : Finite B := hg.finite_zpowers
  obtain ⟨x, hx⟩ := L.finite_focus hq onto B
  have hb : B ≠ ⊥ := by
    intro he
    have hg1 : q g = 1 := Subgroup.mem_bot.mp (he ▸ Subgroup.mem_zpowers _)
    exact h x ⟨g, (kernel_iff hq).mpr hg1, rfl⟩
  obtain ⟨f, hf⟩ := lift_free hl hs hq onto hx (fixes_or_free hl hs hp hq h x) hb
  let b : B := ⟨q g, Subgroup.mem_zpowers _⟩
  obtain ⟨n, hn, he⟩ := (isOfFinOrder_of_finite b).exists_pow_eq_one
  obtain ⟨y, hy⟩ := ht (f b) (isOfFinOrder_iff_pow_eq_one.mpr
    ⟨n, hn, by rw [← map_pow, he, map_one]⟩)
  have heq := Same.preimage (u := f b) (v := g) hq (hf b) y
  rw [hy] at heq
  exact h y heq

/- A point fixed in the orbit space admits a lift of the motion fixing the chosen point. -/
private theorem lift_stabilizer (hq : q.ker = s.kernel) {x : I} (h : s.Same x (g • x)) :
    ∃ u : G, q u = q g ∧ u • x = x := by
  obtain ⟨k, hk, he⟩ := h
  exact ⟨k⁻¹ * g, by rw [map_mul, map_inv, (kernel_iff hq).mp hk, inv_one, one_mul],
    by rw [mul_smul, ← he, inv_smul_smul]⟩

private theorem finite_order_lift [Nonempty I] (hl : L.Geodesic) (hs : s.Deep) (hp : FreePairs G I)
    (hq : q.ker = s.kernel) (onto : Function.Surjective q)
    (ht : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x)
    {b : K} (hb : IsOfFinOrder b) : ∃ (u : G) (x : I), q u = b ∧ u • x = x := by
  obtain ⟨g, rfl⟩ := onto b
  obtain ⟨x, hx⟩ := finite_order_fixed hl hs hp hq onto ht hb
  obtain ⟨u, he, hu⟩ := lift_stabilizer hq hx
  exact ⟨u, x, he, hu⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## The action on the orbit space of the rotation kernel -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set

variable {G I K : Type} [Group G] [Group K] [MulAction G I] (s : System G I)

/-- The equivalence relation of lying in the same orbit of the rotation kernel. -/
@[expose] public def rel : Setoid I := ⟨s.Same, ⟨Same.refl s, Same.symm, Same.trans⟩⟩

/-- The orbit space of the rotation kernel. -/
public abbrev Space := Quotient s.rel

/-- The orbit of a vertex under the rotation kernel. -/
@[expose] public def point (x : I) : s.Space := Quotient.mk s.rel x

private theorem point_eq {x y : I} : s.point x = s.point y ↔ s.Same x y :=
  ⟨Quotient.exact, fun h => Quotient.sound (s := s.rel) h⟩

/-- Every point of the orbit space has a representative. -/
public theorem points : Function.Surjective s.point := fun z => ⟨z.out, Quotient.out_eq z⟩

variable {s} {q : G →* K}

/-- The action of `K` on the orbit space intertwines the original action via `q`. -/
@[expose] public def Descends (s : System G I) (q : G →* K) [MulAction K s.Space] : Prop :=
  ∀ (g : G) (x : I), q g • s.point x = s.point (g • x)

/-- A surjection with kernel the rotation kernel induces an action on the orbit space. -/
public theorem descend (hq : q.ker = s.kernel) (onto : Function.Surjective q) :
    ∃ _ : MulAction K s.Space, s.Descends q := by
  classical
  let f (k : K) (z : s.Space) := s.point ((Function.surjInv onto k) • z.out)
  have he (g : G) (x : I) : f (q g) (s.point x) = s.point (g • x) := by
    apply s.point_eq.mpr
    have hx : s.Same (s.point x).out x := s.point_eq.mp (Quotient.out_eq _)
    exact (hx.move _).trans (Same.preimage hq (Function.surjInv_eq onto _) x)
  let a : MulAction K s.Space :=
    { smul := f
      one_smul := by
        intro z
        obtain ⟨x, rfl⟩ := s.points z
        have h := he 1 x
        rwa [map_one, one_smul] at h
      mul_smul := by
        intro k l z
        obtain ⟨x, rfl⟩ := s.points z
        obtain ⟨u, rfl⟩ := onto k
        obtain ⟨v, rfl⟩ := onto l
        change f (q u * q v) (s.point x) = f (q u) (f (q v) (s.point x))
        rw [← map_mul, he (u * v) x, he v x, he u (v • x), mul_smul] }
  exact ⟨a, he⟩

/-- A deep geodesic rotation quotient preserves trivial pointwise pair stabilizers. -/
public theorem Descends.free [MulAction K s.Space] (hd : s.Descends q)
    {L : s.Length} (hl : L.Geodesic) (hs : s.Deep) (hp : FreePairs G I)
    (hq : q.ker = s.kernel) (onto : Function.Surjective q) : FreePairs K s.Space := by
  intro k a b hn ha hb
  obtain ⟨x, rfl⟩ := s.points a
  obtain ⟨y, rfl⟩ := s.points b
  obtain ⟨g, rfl⟩ := onto k
  rw [hd] at ha hb
  exact (kernel_iff hq).mp (orbit_free hl hs.wide hp (mt (s.point_eq).mpr hn)
    (s.point_eq.mp ha.symm) (s.point_eq.mp hb.symm))

/-- Deep geodesic quotients with free pairs preserve fixed points for torsion. -/
public theorem Descends.torsion [MulAction K s.Space] [Nonempty I] (hd : s.Descends q)
    {L : s.Length} (hl : L.Geodesic) (hs : s.Deep) (hp : FreePairs G I)
    (hq : q.ker = s.kernel) (onto : Function.Surjective q)
    (ht : ∀ u : G, IsOfFinOrder u → ∃ x : I, u • x = x) :
    ∀ k : K, IsOfFinOrder k → ∃ x : s.Space, k • x = x := by
  intro k hk
  obtain ⟨u, x, rfl, hu⟩ := finite_order_lift hl hs hp hq onto ht hk
  exact ⟨s.point x, by rw [hd, hu]⟩

/-- In the induced quotient action each point stabilizer is the image of the original one. -/
public theorem Descends.stab [MulAction K s.Space] (hd : s.Descends q) (hq : q.ker = s.kernel)
    (onto : Function.Surjective q) (x : I) :
    MulAction.stabilizer K (s.point x) = (MulAction.stabilizer G x).map q := by
  ext k
  rw [MulAction.mem_stabilizer_iff, Subgroup.mem_map]
  constructor
  · intro h
    obtain ⟨g, rfl⟩ := onto k
    rw [hd] at h
    obtain ⟨u, he, hu⟩ := lift_stabilizer hq (s.point_eq.mp h.symm)
    exact ⟨u, hu, he⟩
  · rintro ⟨u, hu, rfl⟩
    rw [hd, MulAction.mem_stabilizer_iff.mp hu]

namespace Length

variable (L : s.Length)

/-- The integer distance on the orbit space. -/
@[expose] public noncomputable def metric (x y : s.Space) := L.dist x.out y.out

/-- Distance of projected points equals orbit distance of their representatives. -/
public theorem project (x y : I) : L.metric (s.point x) (s.point y) = L.dist x y :=
  L.dist_congr (s.point_eq.mp (Quotient.out_eq _)) (s.point_eq.mp (Quotient.out_eq _))

/-- Two points of the orbit space are equal exactly when their distance is zero. -/
public theorem metric_zero (x y : s.Space) : L.metric x y = 0 ↔ x = y := by
  obtain ⟨a, rfl⟩ := s.points x
  obtain ⟨b, rfl⟩ := s.points y
  rw [L.project, s.point_eq, L.dist_eq_zero]

/-- The metric on the orbit space is symmetric. -/
public theorem metric_symm (x y : s.Space) : L.metric x y = L.metric y x := L.dist_symm _ _

/-- The metric on the orbit space satisfies the triangle inequality. -/
public theorem metric_tri (x y z : s.Space) : L.metric x z ≤ L.metric x y + L.metric y z :=
  L.dist_tri _ _ _

/-- An action descending along a surjective homomorphism preserves the orbit metric. -/
public theorem metric_move [MulAction K s.Space] (hd : s.Descends q) (onto : Function.Surjective q)
    (k : K) (x y : s.Space) : L.metric (k • x) (k • y) = L.metric x y := by
  obtain ⟨a, rfl⟩ := s.points x
  obtain ⟨b, rfl⟩ := s.points y
  obtain ⟨g, rfl⟩ := onto k
  rw [hd, hd, L.project, L.project, L.dist_move]

/-- The four-point constant for the original distance works on the orbit space. -/
public theorem metric_four {δ : ℕ} (h : FourPoint L.D δ) : FourPoint L.metric δ :=
  fun x y z w => L.four_point h x.out y.out z.out w.out

/-- Geodesicity of the original distance gives shortest walks in the orbit space. -/
public theorem metric_walk (hl : L.Geodesic) (x y : s.Space) :
    ∃ f : ℕ → s.Space, f 0 = x ∧ f (L.metric x y) = y ∧
      ∀ i < L.metric x y, L.metric (f i) (f (i + 1)) ≤ 1 := by
  obtain ⟨a, rfl⟩ := s.points x
  obtain ⟨b, rfl⟩ := s.points y
  obtain ⟨k, hk, he⟩ := L.minimizer a b
  obtain ⟨f, hf⟩ := hl a (k • b)
  rw [L.project, ← he]
  refine ⟨s.point ∘ f, congrArg s.point hf.start, ?_, ?_⟩
  · exact (congrArg s.point hf.finish).trans (s.point_eq.mpr (Same.symm ⟨k, hk, rfl⟩))
  · intro i hi
    rw [Function.comp_apply, Function.comp_apply, L.project]
    exact (L.dist_le _ _).trans (hf.step i hi)

end Length
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

/-! ## Finite edge orbits and detours around a fixed vertex -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System

open Set
open scoped ENNReal

variable {G I K : Type} [Group G] [Group K] [MulAction G I] {s : System G I}
  {L : s.Length} {p x y : I} {q : G →* K}

/-- A finite set of ordered edges meets every orbit of pairs at distance one. -/
@[expose] public def EdgeFinite (G : Type) [Group G] [MulAction G I] (D : I → I → ℕ) : Prop :=
  ∃ E : Set (I × I), E.Finite ∧ ∀ x y, D x y = 1 → ∃ e ∈ E, ∃ g : G, g • e.1 = x ∧ g • e.2 = y

/-- A walk of specified length along edges that avoids `p`, including at both ends. -/
public inductive Detour (D : I → I → ℕ) (p x : I) : ℕ → I → Prop
  | start (h : x ≠ p) : Detour D p x 0 x
  | step {n : ℕ} {y z : I} (h : Detour D p x n y) (hz : z ≠ p) (he : D y z = 1) :
      Detour D p x (n + 1) z

/-- For `x ≠ p`, finitely many elements fixing `p` move `x` by a detour of given length. -/
@[expose] public def FineAt (G : Type) [Group G] [MulAction G I] (D : I → I → ℕ) (p : I) : Prop :=
  ∀ x, x ≠ p → ∀ n, {g : G | g • p = p ∧ Detour D p x n (g • x)}.Finite

/-- Only finitely many elements fixing `p` move a given other vertex by bounded angle at `p`. -/
@[expose] public def ProperAngle (s : System G I) (p : I) : Prop :=
  ∀ x, x ≠ p → ∀ n : ℕ, {g : G | g • p = p ∧ s.d p x (g • x) ≤ n * s.t}.Finite

/-- Finiteness of edge orbits passes to the induced action on the orbit space. -/
public theorem edge_orbits [MulAction K s.Space] (hd : s.Descends q) (h : EdgeFinite G L.D) :
    EdgeFinite K L.metric := by
  obtain ⟨E, he, hc⟩ := h
  let f (e : I × I) := (s.point e.1, s.point e.2)
  refine ⟨f '' E, he.image f, ?_⟩
  intro u v huv
  obtain ⟨x, rfl⟩ := s.points u
  obtain ⟨y, rfl⟩ := s.points v
  rw [L.project] at huv
  obtain ⟨g, hg, h1⟩ := L.minimizer x y
  obtain ⟨e, he, k, hk, hl⟩ := hc x _ (h1.trans huv)
  refine ⟨f e, Set.mem_image_of_mem _ he, q k, ?_, ?_⟩
  · change q k • s.point e.1 = s.point x
    rw [hd, hk]
  · change q k • s.point e.2 = s.point y
    rw [hd, hl]
    exact s.point_eq.mpr (Same.symm ⟨g, hg, rfl⟩)

private theorem adjacent_near (L : s.Length) (hx : ¬s.Same p x) (hy : ¬s.Same p y)
    (he : L.dist x y = 1) : L.Near p x y (2 * s.t) := by
  obtain ⟨a, b, ha, hb, h1, h2, h3⟩ := lift_triangle (L.band (L.dist p x)) (L.band (L.dist x y))
    (L.band (L.dist y p)) (by
      calc
        _ = 6 * s.t := by ring
        _ ≤ _ := by gcongr; norm_num) (L.shortest p x) (L.shortest x y) (L.shortest y p)
  rw [L.symm, L.dist_symm] at h3
  have hma := Length.AtMin.of_le ha h1
  have hmb := Length.AtMin.of_le hb h3
  refine ⟨a, b, hma, hmb, ?_⟩
  by_contra! hn
  have ht := L.cut (hma.ne hx) (hmb.ne hy) hn
  have h4 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp (hma.ne hx))
  have h5 := Nat.pos_of_ne_zero (mt (L.zero _ _).mp (hmb.ne hy).symm)
  omega

private theorem inactive_edge (hl : L.Geodesic) (hp : s.rot p = ⊥)
    (hx : ¬s.Same p x) (hy : ¬s.Same p y)
    (h1 : L.D p x = L.dist p x) (h2 : L.D p y = L.dist p y) (he : L.dist x y = 1) :
    s.d p x y ≤ 32 * s.t := by
  have hb : L.Near p x y (16 * s.t) := by
    obtain ⟨a, b, ha, hb, hh⟩ := adjacent_near L hx hy he
    exact ⟨a, b, ha, hb, hh.trans (by gcongr; norm_num)⟩
  obtain ⟨r, hr, he'⟩ := hb.align hl hx hy ⟨Same.refl _ _, h1⟩ ⟨Same.refl _ _, h2⟩
  rw [hp, Subgroup.mem_bot] at hr
  rwa [hr, one_smul] at he'

private theorem detour_bound (hl : L.Geodesic) (hp : s.rot p = ⊥) (hx : ¬s.Same p x)
    (h1 : L.D p x = L.dist p x) {n : ℕ} {z : s.Space}
    (hd : Detour L.metric (s.point p) (s.point x) n z) :
    ∀ y, s.point y = z → L.D p y = L.dist p y → ¬s.Same p y ∧ s.d p x y ≤ (8 + 32 * n) * s.t := by
  induction hd with
  | start _ =>
    intro y he h2
    have hxy := s.point_eq.mp he.symm
    obtain ⟨r, hr, ht⟩ := Length.directions hl (Same.ne hx).symm hxy h1 h2
    rw [hp, Subgroup.mem_bot] at hr
    rw [hr, one_smul] at ht
    exact ⟨fun h => hx (h.trans hxy.symm), by simpa using ht⟩
  | @step n u v _ hv he ih =>
    intro y hy h2
    have hn : ¬s.Same p y := fun h => hv (hy.symm.trans (s.point_eq.mpr h).symm)
    obtain ⟨w, rfl⟩ := s.points u
    obtain ⟨a, ha⟩ := L.atMin_exists p w
    have he' := s.point_eq.mpr ha.1.symm
    obtain ⟨hn', ht⟩ := ih a he' ha.eq
    have heq : L.dist a y = 1 := by rw [← L.project, he', hy, he]
    have h3 := inactive_edge hl hp hn' hn ha.eq h2 heq
    refine ⟨hn, (s.ax.triangle _ _ _ _ (Same.ne hx).symm (Same.ne hn').symm
      (Same.ne hn).symm).trans ((add_le_add ht h3).trans (le_of_eq ?_))⟩
    push_cast
    ring

/-- An inactive vertex with proper angles has fine image in a geodesic rotation quotient. -/
public theorem descend_fine [MulAction K s.Space] (hl : L.Geodesic) (hp : s.rot p = ⊥)
    (h : s.ProperAngle p) (hd : s.Descends q) (hq : q.ker = s.kernel)
    (onto : Function.Surjective q) : FineAt K L.metric (s.point p) := by
  intro u hu n
  obtain ⟨x, rfl⟩ := s.points u
  obtain ⟨a, ha⟩ := L.atMin_exists p x
  have hn : ¬s.Same p a := fun he => hu (s.point_eq.mpr (ha.1.trans he.symm))
  apply ((h a (Same.ne hn).symm (8 + 32 * n)).image q).subset
  rintro k ⟨hk, ht⟩
  obtain ⟨g, hg, rfl⟩ := Subgroup.mem_map.mp
    (show k ∈ (MulAction.stabilizer G p).map q from (hd.stab hq onto p) ▸
      (show k ∈ MulAction.stabilizer K (s.point p) from hk))
  have hgp := MulAction.mem_stabilizer_iff.mp hg
  have hm : L.D p (g • a) = L.dist p (g • a) := by
    have he := (L.move g p a).trans (ha.eq.trans (L.dist_move g p a).symm)
    rwa [hgp] at he
  rw [s.point_eq.mpr ha.1, hd] at ht
  have hh := (detour_bound hl hp hn ha.eq ht (g • a) rfl hm).2
  exact ⟨g, ⟨hgp, by simpa using hh⟩, rfl⟩

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.System
