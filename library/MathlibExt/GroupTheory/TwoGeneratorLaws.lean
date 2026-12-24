/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.Commutator.Basic
import Mathlib.Algebra.Group.Subgroup.Pointwise
import Mathlib.Tactic.Group

/-!
# Cancellation in two-generator groups

Count steps from a base vertex using a group length. The local rule that any two descents
agree up to the stabilizer gives the common-prefix inequality without a choice of paths.

`TreeLength.commutator_sq` applies this to a generating pair. Minimize the total length of
a counterexample. Cancellation forces one generator to fix a vertex. Moving the base point
there and minimizing again would make the vertex stabilizer too small.
-/

/-- A natural length with the local rules of distance from a vertex in a tree. A step is a
left multiplier of length one. Two steps shortening the same element differ on the left by
an element of length zero. -/
public structure TreeLength (G : Type*) [Group G] where
  /-- Number of steps. -/
  len : G → ℕ
  /-- The identity fixes the base vertex. -/
  one : len 1 = 0
  /-- Multiplication by a stabilizer element does not affect length. -/
  left : ∀ {a}, len a = 0 → ∀ x, len (a * x) = len x
  /-- A step changes length by one. -/
  step : ∀ {e}, len e = 1 → ∀ x, len (e * x) + 1 = len x ∨ len (e * x) = len x + 1
  /-- Every positive length can be shortened. -/
  descend : ∀ {x}, 0 < len x → ∃ e, len e = 1 ∧ len (e * x) + 1 = len x
  /-- The descending direction is unique. -/
  unique : ∀ {x e f}, len e = 1 → len f = 1 → len (e * x) < len x → len (f * x) < len x →
    len (e * f⁻¹) = 0

namespace TreeLength

variable {G : Type*} [Group G] (T : TreeLength G) {x y z e : G}

local notation "L" => T.len

theorem inv_zero (hx : L x = 0) : L x⁻¹ = 0 := by
  simpa [T.one] using (T.left hx x⁻¹).symm

theorem inv_step (he : L e = 1) : L e⁻¹ = 1 := by
  have := T.step he e⁻¹
  rw [mul_inv_cancel, T.one] at this
  omega

/-- The length of a product is at most the sum of the lengths. -/
public theorem mul_le (x y : G) : L (x * y) ≤ L x + L y := by
  induction h : L x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx : L x = 0
    · rw [T.left hx]; omega
    obtain ⟨e, he, hd⟩ := T.descend (Nat.pos_of_ne_zero hx)
    have := ih _ (show L (e * x) < n by omega) _ rfl
    have hs := T.step he (x * y)
    rw [← mul_assoc] at hs
    omega

theorem inv_le (x : G) : L x⁻¹ ≤ L x := by
  induction h : L x using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    by_cases hx : L x = 0
    · rw [T.inv_zero hx]; omega
    obtain ⟨e, he, hd⟩ := T.descend (Nat.pos_of_ne_zero hx)
    have := ih _ (show L (e * x) < n by omega) _ rfl
    have hb := T.mul_le (e * x)⁻¹ e
    rw [mul_inv_rev, inv_mul_cancel_right] at hb
    rw [mul_inv_rev] at this
    omega

/-- Inversion preserves length. -/
public theorem inv (x : G) : L x⁻¹ = L x := by
  exact le_antisymm (T.inv_le x) (by simpa using T.inv_le x⁻¹)

theorem right (hx : L x = 0) (y : G) : L (y * x) = L y := by
  rw [← T.inv, mul_inv_rev, T.left (T.inv_zero hx), T.inv]

/-- Twice the length of the initial segment shared by two paths from the base vertex. -/
private def overlap (x y : G) : ℕ := L x + L y - L (x⁻¹ * y)

local notation "C" => T.overlap

theorem overlap_eq (x y : G) : C x y + L (x⁻¹ * y) = L x + L y := by
  have h := T.mul_le x⁻¹ y
  rw [T.inv] at h
  exact Nat.sub_add_cancel h

theorem symm (x y : G) : C x y = C y x := by
  unfold overlap
  rw [add_comm, ← T.inv (x⁻¹ * y), mul_inv_rev, inv_inv]

theorem bound (x y : G) : C x y ≤ 2 * L x := by
  have h := T.mul_le x (x⁻¹ * y)
  rw [mul_inv_cancel_left] at h
  have := T.overlap_eq x y
  omega

theorem translate (e x y : G) : L ((e * x)⁻¹ * (e * y)) = L (x⁻¹ * y) := by
  rw [mul_inv_rev, mul_assoc, inv_mul_cancel_left]

-- Once two directions diverge, the distance is the sum of the two lengths.
theorem diverge (he : L e = 1) (hx : L (e * x) < L x) (hy : L y < L (e * y)) :
    C x y = 0 := by
  induction h : L x using Nat.strong_induction_on generalizing x y e with
  | ind n ih =>
    have hs := T.step he x
    have ht := T.step he y
    have hd := T.translate e x y
    have hc := T.overlap_eq x y
    by_cases hz : L (e * x) = 0
    · rw [T.left (T.inv_zero hz)] at hd
      omega
    obtain ⟨f, hf, hfx⟩ := T.descend (Nat.pos_of_ne_zero hz)
    have hfy : L (e * y) < L (f * (e * y)) := by
      rcases T.step hf (e * y) with hf' | hf'
      · have h0 := T.unique hf (T.inv_step he) (x := e * y) (by omega)
          (by rwa [inv_mul_cancel_left])
        rw [inv_inv] at h0
        have := T.left h0 x
        rw [mul_assoc] at this
        omega
      · omega
    have hi := ih _ (show L (e * x) < n by omega) hf (by omega) hfy rfl
    have ht' := T.overlap_eq (e * x) (e * y)
    omega

theorem peel (he : L e = 1) (hx : L (e * x) < L x) (h : 0 < C x y) :
    L (e * y) + 1 = L y ∧ C (e * x) (e * y) + 2 = C x y := by
  have h1 := T.step he x
  have h2 := T.step he y
  have h3 := T.overlap_eq x y
  have h4 := T.overlap_eq (e * x) (e * y)
  rw [T.translate] at h4
  have : ¬ L y < L (e * y) := fun hy => (Nat.ne_of_gt h) (T.diverge he hx hy)
  omega

theorem even (x y : G) : C x y % 2 = 0 := by
  induction h : L x using Nat.strong_induction_on generalizing x y with
  | ind n ih =>
    by_cases h0 : C x y = 0
    · simp [h0]
    have := T.bound x y
    obtain ⟨e, he, hx⟩ := T.descend (x := x) (by omega)
    have hp := T.peel he (x := x) (by omega) (Nat.pos_of_ne_zero h0)
    have hi := ih _ (show L (e * x) < n by omega) (e * x) (e * y) rfl
    omega

theorem common (x y z : G) : min (C x y) (C y z) ≤ C x z := by
  induction h : L y using Nat.strong_induction_on generalizing x y z with
  | ind n ih =>
    rw [T.symm x y]
    by_cases h0 : C y x = 0 ∨ C y z = 0
    · omega
    have := T.bound y x
    obtain ⟨e, he, hy⟩ := T.descend (x := y) (by omega)
    obtain ⟨hx, hx'⟩ := T.peel he (x := y) (y := x) (by omega) (by omega)
    obtain ⟨hz, hz'⟩ := T.peel he (x := y) (y := z) (by omega) (by omega)
    have hi := ih _ (show L (e * y) < n by omega) (e * x) (e * y) (e * z) rfl
    rw [T.symm (e * x) (e * y)] at hi
    have ht := T.overlap_eq (e * x) (e * z)
    rw [T.translate] at ht
    have := T.overlap_eq x z
    omega

-- A prefix of x is represented by any p for which L p + L (p⁻¹ * x) = L x.
theorem exists_prefix (x : G) (n : ℕ) (hn : n ≤ L x) :
    ∃ p, L p = n ∧ L p + L (p⁻¹ * x) = L x := by
  induction n generalizing x with
  | zero => exact ⟨1, T.one, by simp [T.one]⟩
  | succ n ih =>
    obtain ⟨e, he, hx⟩ := T.descend (x := x) (by omega)
    obtain ⟨p, hp, hp'⟩ := ih (e * x) (by omega)
    refine ⟨e⁻¹ * p, ?_⟩
    have h := T.mul_le e⁻¹ p
    rw [T.inv] at h
    have hk := T.mul_le (e⁻¹ * p) ((e⁻¹ * p)⁻¹ * x)
    rw [mul_inv_cancel_left, mul_inv_rev, inv_inv, mul_assoc] at hk
    rw [mul_inv_rev, inv_inv, mul_assoc]
    omega

theorem prefix_of_overlap (hp : L z + L (z⁻¹ * x) = L x) (h : 2 * L z ≤ C x y) :
    L z + L (z⁻¹ * y) = L y := by
  have := T.common z x y
  have := T.overlap_eq z x
  have := T.overlap_eq z y
  have := T.bound z y
  omega

theorem prefix_dist {p q : G} (hp : L p + L (p⁻¹ * x) = L x)
    (hq : L q + L (q⁻¹ * x) = L x) (hle : L p ≤ L q) :
    L p + L (p⁻¹ * q) = L q := by
  apply T.prefix_of_overlap hp
  rw [T.symm]
  have := T.overlap_eq q x
  omega

theorem reverse_prefix {p : G} (hp : L p + L (p⁻¹ * x⁻¹) = L x⁻¹) :
    L (x * p) + L ((x * p)⁻¹ * x) = L x ∧ L (x * p) + L p = L x := by
  rw [← mul_inv_rev, T.inv, T.inv] at hp
  rw [mul_inv_rev, inv_mul_cancel_right, T.inv]
  omega

theorem strip {p : G} (h : 2 * L p ≤ L x) (hp : L p + L (p⁻¹ * x) = L x)
    (hp' : L p + L (p⁻¹ * x⁻¹) = L x⁻¹) : 2 * L p + L (p⁻¹ * x * p) = L x := by
  obtain ⟨hq, hq'⟩ := T.reverse_prefix hp'
  have := T.prefix_dist hp hq (by omega)
  rw [mul_assoc]
  omega

-- If both directions agree through the middle, x fixes a vertex. For an odd length
-- they would have to agree on both central vertices, which x would interchange.
theorem midpoint (height : G →* Multiplicative ℤ)
    (h0 : ∀ g, L g = 0 → height g = 1) (h1 : ∀ g, L g = 1 → height g ≠ 1)
    (hx : L x ≤ C x x⁻¹) : ∃ p, L (p⁻¹ * x * p) = 0 := by
  have he := T.even x x⁻¹
  obtain ⟨p, hp, hp'⟩ := T.exists_prefix x (L x / 2) (by omega)
  have hpi := T.prefix_of_overlap hp' (show 2 * L p ≤ C x x⁻¹ by omega)
  have hl := T.strip (by omega) hp' hpi
  by_cases hc : L (p⁻¹ * x * p) = 0
  · exact ⟨p, hc⟩
  obtain ⟨q, hq, hq'⟩ := T.exists_prefix x (L p + 1) (by omega)
  have hqi := T.prefix_of_overlap hq' (show 2 * L q ≤ C x x⁻¹ by omega)
  obtain ⟨hu, hu'⟩ := T.reverse_prefix hpi
  obtain ⟨hv, hv'⟩ := T.reverse_prefix hqi
  have hpu := T.prefix_dist hq' hu (by omega)
  have hpv := T.prefix_dist hp' hv (by omega)
  have ha := h0 (q⁻¹ * (x * p)) (by omega)
  have hb := h0 (p⁻¹ * (x * q)) (by omega)
  have hd := h1 (p⁻¹ * x * p) (by omega)
  simp only [map_mul, map_inv] at ha hb hd
  change -(height q).toAdd + ((height x).toAdd + (height p).toAdd) = (0 : ℤ) at ha
  change -(height p).toAdd + ((height x).toAdd + (height q).toAdd) = (0 : ℤ) at hb
  change -(height p).toAdd + (height x).toAdd + (height p).toAdd ≠ (0 : ℤ) at hd
  omega

-- Products in the stabilizer D are absorbed into the next step or kept at the end.
private inductive Path (D : Subgroup G) (S : G → Prop) : G → G → Prop where
  | last {s d} : S s → d ∈ D → Path D S s (s * d)
  | cons {s t g} : S s → s * t ∉ D → Path D S t g → Path D S s (s * g)

variable {D : Subgroup G} {S : G → Prop} {s t g d : G}

theorem Path.start (h : Path D S s g) : S s := by cases h <;> assumption

theorem Path.left (hs : ∀ d ∈ D, ∀ s, S s → S (d * s)) (hd : d ∈ D) (h : Path D S s g) :
    Path D S (d * s) (d * g) := by
  cases h with
  | last h1 h2 => rw [← mul_assoc]; exact .last (hs _ hd _ h1) h2
  | cons h1 h2 h3 =>
    rw [← mul_assoc]
    exact .cons (hs _ hd _ h1) (by rwa [mul_assoc, D.mul_mem_cancel_left hd]) h3

private def Normal (D : Subgroup G) (S : G → Prop) (g : G) := g ∈ D ∨ ∃ s, Path D S s g

theorem prepend (hs : ∀ d ∈ D, ∀ s, S s → S (d * s)) (hx : x ∈ D ∨ S x)
    (hg : Normal D S g) : Normal D S (x * g) := by
  rcases hg with hd | ⟨s, h⟩
  · exact hx.elim (fun h => .inl (D.mul_mem h hd)) (fun h => .inr ⟨x, .last h hd⟩)
  rcases hx with hd | hx
  · exact .inr ⟨_, h.left hs hd⟩
  by_cases hxs : x * s ∈ D
  · cases h with
    | last _ hd => rw [← mul_assoc]; exact .inl (D.mul_mem hxs hd)
    | cons _ _ h => rw [← mul_assoc]; exact .inr ⟨_, h.left hs hxs⟩
  exact .inr ⟨_, .cons hx hxs h⟩

-- At each join the part of the next step surviving in the suffix is strictly longer
-- than the overlap at this join. Thus the rest of the suffix does not affect the cost.
theorem path_bound (hd : ∀ d ∈ D, L d = 0) (hp : ∀ s, S s → 0 < L s)
    (hpairs : ∀ r s, S r → S s → r * s ∉ D →
      C r⁻¹ s < 2 * L r ∧ C r⁻¹ s < 2 * L s)
    (htriples : ∀ r s t, S r → S s → S t → r * s ∉ D → s * t ∉ D →
      C r⁻¹ s + C s⁻¹ t < 2 * L s)
    (h : Path D S s g) : 0 < L g ∧ ∀ r, S r → r * s ∉ D → C r⁻¹ s < C s g := by
  induction h with
  | @last s d hs h =>
    have hl := T.right (hd d h) s
    have he := T.overlap_eq s (s * d)
    rw [inv_mul_cancel_left, hd d h] at he
    refine ⟨by rw [hl]; exact hp s hs, fun r hr hrs => ?_⟩
    have := (hpairs r s hr hs hrs).2
    omega
  | @cons s t g hs hst h ih =>
    have ht := h.start
    have hgt := ih.2 s hs hst
    have hmin := T.common s⁻¹ g t
    rw [T.symm g t] at hmin
    have hsg := T.overlap_eq s⁻¹ g
    rw [inv_inv, T.inv] at hsg
    have he := T.overlap_eq s (s * g)
    rw [inv_mul_cancel_left] at he
    constructor
    · have hb := T.bound (s * g) s
      rw [T.symm] at hb
      have := (hpairs s t hs ht hst).1
      omega
    · intro r hr hrs
      have := htriples r s t hr hs ht hrs hst
      omega

theorem not_generate (hgen : Subgroup.closure {x, y} = ⊤)
    (hxy : ∀ u ∈ ({x, y} : Set G), (u ∈ D ∨ S u) ∧ (u⁻¹ ∈ D ∨ S u⁻¹))
    (hleft : ∀ d ∈ D, ∀ s, S s → S (d * s)) (hd : ∀ d ∈ D, L d = 0)
    (hmiss : ∃ z, L z = 0 ∧ z ∉ D) (hp : ∀ s, S s → 0 < L s)
    (hpairs : ∀ r s, S r → S s → r * s ∉ D →
      C r⁻¹ s < 2 * L r ∧ C r⁻¹ s < 2 * L s)
    (htriples : ∀ r s t, S r → S s → S t → r * s ∉ D → s * t ∉ D →
      C r⁻¹ s + C s⁻¹ t < 2 * L s) : False := by
  obtain ⟨z, hz, hn⟩ := hmiss
  have h : z ∈ Subgroup.closure {x, y} := by rw [hgen]; trivial
  have hnz : Normal D S z := by
    clear hz hn
    induction h using Subgroup.closure_induction_left with
    | one => exact .inl D.one_mem
    | mul_left u hu _ _ ih => exact prepend hleft (hxy u hu).1 ih
    | inv_mul_cancel u hu _ _ ih => exact prepend hleft (hxy u hu).2 ih
  obtain ⟨_, h⟩ := hnz.resolve_left hn
  exact (Nat.ne_of_gt (T.path_bound hd hp hpairs htriples h).1) hz

open scoped commutatorElement

-- Quantifying over subgroups makes preservation of generation under Nielsen moves direct.
private structure Bad (x y : G) : Prop where
  gen : ∀ H : Subgroup G, x ∈ H → y ∈ H → ∀ z, z ∈ H
  fail : ⁅x, y⁆ ^ 2 ≠ 1

namespace Bad

theorem closure (h : Bad x y) : Subgroup.closure {x, y} = ⊤ := by
  apply (Subgroup.eq_top_iff' _).2
  exact h.gen _ (Subgroup.subset_closure (by simp)) (Subgroup.subset_closure (by simp))

theorem swap (h : Bad x y) : Bad y x := by
  refine ⟨fun H hy hx => h.gen H hx hy, fun he => h.fail ?_⟩
  rw [show ⁅x, y⁆ ^ 2 = (⁅y, x⁆ ^ 2)⁻¹ by simp [commutatorElement_def, pow_two, mul_assoc], he,
    inv_one]

theorem invert (h : Bad x y) : Bad x⁻¹ y := by
  refine ⟨fun H hx => h.gen H (H.inv_mem_iff.mp hx), fun he => h.swap.fail ?_⟩
  rw [show ⁅y, x⁆ ^ 2 = x * ⁅x⁻¹, y⁆ ^ 2 * x⁻¹ by
    simp only [commutatorElement_def, pow_two]; group, he, mul_one, mul_inv_cancel]

theorem subtract (h : Bad x y) : Bad x (x⁻¹ * y) := by
  refine ⟨fun H hx hy => h.gen H hx (by simpa using H.mul_mem hx hy), fun he => h.fail ?_⟩
  rw [show ⁅x, y⁆ ^ 2 = x * ⁅x, x⁻¹ * y⁆ ^ 2 * x⁻¹ by
    simp only [commutatorElement_def, pow_two]; group, he, mul_one, mul_inv_cancel]

theorem conjugate (h : Bad x y) (p : G) : Bad (p⁻¹ * x * p) (p⁻¹ * y * p) := by
  refine ⟨fun H hx hy z => ?_, fun he => h.fail ?_⟩
  · have hz := h.gen (H.comap (MulAut.conj p⁻¹).toMonoidHom)
      (by simpa [MulAut.conj_apply] using hx) (by simpa [MulAut.conj_apply] using hy)
      (p * z * p⁻¹)
    simpa [MulAut.conj_apply, mul_assoc] using hz
  · rw [show ⁅x, y⁆ ^ 2 = p * ⁅p⁻¹ * x * p, p⁻¹ * y * p⁆ ^ 2 * p⁻¹ by
      simp only [commutatorElement_def, pow_two]; group, he, mul_one, mul_inv_cancel]

end Bad

private structure Shortest (x y : G) : Prop extends Bad x y where
  least : ∀ u v, Bad u v → L x + L y ≤ L u + L v

variable {T}

theorem Shortest.swap (h : T.Shortest x y) : T.Shortest y x :=
  ⟨h.toBad.swap, fun u v huv => by rw [add_comm]; exact h.least u v huv⟩

theorem Shortest.invert (h : T.Shortest x y) : T.Shortest x⁻¹ y :=
  ⟨h.toBad.invert, fun u v huv => by rw [T.inv]; exact h.least u v huv⟩

theorem Shortest.bound (h : T.Shortest x y) : C x y ≤ L x := by
  have := h.least _ _ h.toBad.subtract
  have := T.overlap_eq x y
  omega

-- Equality at both joins would consume the middle step. At its midpoint the
-- simultaneous change of base point and Nielsen move y ↦ yx⁻¹ shortens the pair.
theorem Shortest.no_tie (h : T.Shortest x y) (hx : 0 < L x) (h1 : C x y = L x)
    (h2 : C x⁻¹ y⁻¹ = L x) : False := by
  have he := T.even x y
  obtain ⟨p, hp, hp'⟩ := T.exists_prefix x (L x / 2) (by omega)
  have hpy := T.prefix_of_overlap hp' (show 2 * L p ≤ C x y by omega)
  let q := x⁻¹ * p
  have hq : L q = L p := by
    dsimp [q]
    rw [← T.inv, mul_inv_rev, inv_inv]
    omega
  have hqi : L q + L (q⁻¹ * x⁻¹) = L x⁻¹ := by
    rw [hq, T.inv]
    simp only [q, mul_inv_rev, inv_inv, mul_inv_cancel_right, T.inv]
    omega
  have hqy := T.prefix_of_overlap hqi (show 2 * L q ≤ C x⁻¹ y⁻¹ by omega)
  obtain ⟨hy, hy'⟩ := T.reverse_prefix hqy
  have hb := h.swap.bound
  rw [T.symm] at hb
  have hd := T.prefix_dist hpy hy (by omega)
  have hl := T.mul_le (p⁻¹ * x) p
  have hbad : Bad x (y * x⁻¹) := by
    refine ⟨fun H hx hy => h.gen H hx (by simpa using H.mul_mem hy hx), ?_⟩
    rw [show ⁅x, y * x⁻¹⁆ = ⁅x, y⁆ by simp [commutatorElement_def, mul_assoc]]
    exact h.fail
  have hm := h.least _ _ (hbad.conjugate p)
  rw [mul_assoc p⁻¹ (y * x⁻¹), mul_assoc y x⁻¹] at hm
  change L x + L y ≤ L (p⁻¹ * x * p) + L (p⁻¹ * (y * q)) at hm
  omega

private def Letter (x y u : G) : Prop := u = x ∨ u = x⁻¹ ∨ u = y ∨ u = y⁻¹

theorem Letter.inv (h : Letter x y s) : Letter x y s⁻¹ := by
  unfold Letter at *
  rcases h with rfl | rfl | rfl | rfl <;> simp

theorem Shortest.orient (h : T.Shortest x y) (hs : Letter x y s) :
    ∃ u, T.Shortest s u ∧ ∀ v, Letter x y v → Letter s u v := by
  rcases hs with rfl | rfl | rfl | rfl
  · exact ⟨_, h, fun _ hv => hv⟩
  · exact ⟨_, h.invert, by simp only [Letter, inv_inv]; tauto⟩
  · exact ⟨_, h.swap, by unfold Letter; tauto⟩
  · exact ⟨_, h.swap.invert, by simp only [Letter, inv_inv]; tauto⟩

theorem Shortest.cost (h : T.Shortest x y) (hx : C x x⁻¹ < L x)
    (hz : Letter x y z) (hne : z ≠ x) : C x z ≤ L x ∧ (C x z = L x → z = y ∨ z = y⁻¹) := by
  rcases hz with rfl | rfl | rfl | rfl
  · exact (hne rfl).elim
  · exact ⟨hx.le, fun he => (hx.ne he).elim⟩
  · exact ⟨h.bound, fun _ => .inl rfl⟩
  · exact ⟨h.swap.invert.swap.bound, fun _ => .inr rfl⟩

theorem Shortest.triple (h : T.Shortest x y) (hx : C x x⁻¹ < L x)
    (hs : Letter x y s) (ht : Letter x y t) (hsx : s ≠ x) (htx : t ≠ x⁻¹) :
    C s x + C x⁻¹ t < 2 * L x := by
  rw [T.symm s x]
  obtain ⟨h1, h1'⟩ := h.cost hx hs hsx
  obtain ⟨h2, h2'⟩ := h.invert.cost (by rwa [inv_inv, T.symm, T.inv])
    (z := t) (by simp only [Letter, inv_inv]; unfold Letter at ht; tauto) htx
  rw [T.inv] at h2 h2'
  by_contra! hn
  have he : C x s = L x := by omega
  have hf : C x⁻¹ t = L x := by omega
  have hs' := h1' he
  have ht' := h2' hf
  have hu : t = s ∨ t = s⁻¹ := by
    rcases hs' with rfl | rfl
    · exact ht'
    · rw [inv_inv]; exact ht'.symm
  rcases hu with rfl | rfl
  · have := T.common x t x⁻¹
    rw [T.symm t x⁻¹] at this
    omega
  · have hm : T.Shortest x s := hs'.elim (fun e => e.symm ▸ h)
      (fun e => e.symm ▸ h.swap.invert.swap)
    exact hm.no_tie (by omega) he hf

variable (T)

theorem has_elliptic (height : G →* Multiplicative ℤ)
    (h0 : ∀ g, L g = 0 → height g = 1) (h1 : ∀ g, L g = 1 → height g ≠ 1)
    (hn : ∃ g, L g = 0 ∧ g ≠ 1) (h : Bad x y) : ∃ a b, Bad a b ∧ L a = 0 := by
  classical
  by_contra hab
  have strict {u v} (hb : Bad u v) : C u u⁻¹ < L u := by
    by_contra! hu
    obtain ⟨p, hp⟩ := T.midpoint height h0 h1 hu
    exact hab ⟨_, _, hb.conjugate p, hp⟩
  have hex : ∃ n, ∃ u v, Bad u v ∧ L u + L v = n := ⟨_, _, _, h, rfl⟩
  obtain ⟨u, v, hb, he⟩ := Nat.find_spec hex
  have hm : T.Shortest u v := ⟨hb, fun i j h' => he.trans_le
    (Nat.find_min' hex ⟨i, j, h', rfl⟩)⟩
  have pos {r} (hr : Letter u v r) : 0 < L r := by
    obtain ⟨_, h', _⟩ := hm.orient hr
    exact Nat.zero_lt_of_lt (strict h'.toBad)
  have cost {r s} (hr : Letter u v r) (hs : Letter u v s) (hne : s ≠ r) : C r s < 2 * L r := by
    obtain ⟨_, h', hlet⟩ := hm.orient hr
    have := (h'.cost (strict h'.toBad) (hlet s hs) hne).1
    have := pos hr
    omega
  apply T.not_generate (D := ⊥) (S := Letter u v) hb.closure
  · simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro _ (rfl | rfl) <;> simp [Letter]
  · simp
  · simp [T.one]
  · simpa using hn
  · exact fun _ => pos
  · intro r s hr hs hrs
    have ne : s ≠ r⁻¹ := by rintro rfl; simp at hrs
    constructor
    · simpa only [T.inv] using cost hr.inv hs ne
    · rw [T.symm]; exact cost hs hr.inv ne.symm
  · intro r s t hr hs ht hrs hst
    obtain ⟨_, h', hlet⟩ := hm.orient hs
    exact h'.triple (strict h'.toBad) (hlet _ hr.inv) (hlet _ ht)
      (by rintro rfl; simp at hrs) (by rintro rfl; simp at hst)

variable {a b p : G}

theorem fixed_prefix (ha : L a = 0) (hp : L p + L (p⁻¹ * b) = L b)
    (h : 2 * L p ≤ C b (a * b)) : L (p⁻¹ * a * p) = 0 := by
  have hp' := T.prefix_of_overlap hp h
  have hq : L (a * p) + L ((a * p)⁻¹ * (a * b)) = L (a * b) := by
    rw [T.translate, T.left ha, T.left ha]; exact hp
  have hd := T.prefix_dist hp' hq (by rw [T.left ha])
  rw [T.left ha] at hd
  rw [mul_assoc]; omega

-- The fixed prefixes of the two directions of b cannot meet along [1,b]:
-- otherwise a and bab⁻¹ fix a common vertex.
theorem fixed_sum (hsq : ∀ g, L g = 0 → g ^ 2 = 1) (ha : L a = 0) (h : Bad a b) :
    C b (a * b) + C b⁻¹ (a * b⁻¹) < 2 * L b := by
  by_contra! hsum
  have he := T.even b (a * b)
  have hb := T.bound b (a * b)
  obtain ⟨p, hp, hp'⟩ := T.exists_prefix b (C b (a * b) / 2) (by omega)
  have hpa := T.fixed_prefix ha hp' (by omega)
  have hq : L (b⁻¹ * p) + L ((b⁻¹ * p)⁻¹ * b⁻¹) = L b⁻¹ := by
    simpa using (T.reverse_prefix (x := b⁻¹) (p := p) (by simpa using hp')).1
  have hl : L (b⁻¹ * p) + L p = L b := by
    rw [← T.inv (b⁻¹ * p), mul_inv_rev, inv_inv, add_comm]; exact hp'
  have hqa := T.fixed_prefix ha hq (by omega)
  have hz : L (p⁻¹ * ⁅a, b⁆ * p) = 0 := by
    rw [show p⁻¹ * ⁅a, b⁆ * p = (p⁻¹ * a * p) * ((b⁻¹ * p)⁻¹ * a * (b⁻¹ * p))⁻¹ by
      rw [commutatorElement_def]; group, T.left hpa, T.inv, hqa]
  apply h.fail
  rw [show ⁅a, b⁆ ^ 2 = p * (p⁻¹ * ⁅a, b⁆ * p) ^ 2 * p⁻¹ by simp [pow_two, mul_assoc],
    hsq _ hz, mul_one, mul_inv_cancel]

theorem cross_zero (ha : L a = 0) (hm : ∀ p, L (p⁻¹ * a * p) = 0 → L b ≤ L (p⁻¹ * b * p))
    (hs : C b b⁻¹ < L b) (hr : 0 < C b (a * b)) : C b b⁻¹ = 0 := by
  by_contra! hn
  have := T.even b (a * b)
  have := T.even b b⁻¹
  obtain ⟨p, hp, hp'⟩ := T.exists_prefix b 1 (by omega)
  have hi := T.prefix_of_overlap hp' (show 2 * L p ≤ C b b⁻¹ by omega)
  have := hm p (T.fixed_prefix ha hp' (by omega))
  have := T.strip (by omega) hp' hi
  omega

theorem shift_overlap (ha : L a = 0) (x y : G) : C (a * x) (a * y) = C x y := by
  unfold overlap
  rw [T.left ha, T.left ha, T.translate]

theorem shift_symm (ha : L a = 0) (hai : a⁻¹ = a) (x y : G) : C x (a * y) = C y (a * x) := by
  rw [T.symm, ← T.shift_overlap (T.inv_zero ha) (a * y) x, inv_mul_cancel_left, hai]

-- A bound for cancellation at the end of a step pointing towards z, where z is b or b⁻¹.
private def cost (a b z : G) : ℕ := max (C z (a * z)) (max (C b b⁻¹) (C b (a * b⁻¹)))

theorem cost_sum (hsq : ∀ g, L g = 0 → g ^ 2 = 1) (ha : L a = 0) (hai : a⁻¹ = a)
    (h : Bad a b) (hm : ∀ p, L (p⁻¹ * a * p) = 0 → L b ≤ L (p⁻¹ * b * p))
    (hs : C b b⁻¹ < L b) (hs' : C b (a * b⁻¹) < L b) :
    T.cost a b b + T.cost a b b⁻¹ < 2 * L b := by
  have hsum := T.fixed_sum hsq ha h
  unfold cost
  by_cases hz : C b (a * b) = 0 ∧ C b⁻¹ (a * b⁻¹) = 0
  · omega
  have hm' (p : G) (hp : L (p⁻¹ * a * p) = 0) : L b⁻¹ ≤ L (p⁻¹ * b⁻¹ * p) := by
    rw [T.inv, ← T.inv (p⁻¹ * b⁻¹ * p), mul_inv_rev, mul_inv_rev, inv_inv, inv_inv, ← mul_assoc]
    exact hm p hp
  have hzero : ∀ z : G, (∀ p, L (p⁻¹ * a * p) = 0 → L z ≤ L (p⁻¹ * z * p)) →
      C z z⁻¹ < L z → 0 < C z (a * z) → C z z⁻¹ = 0 ∧ C z (a * z⁻¹) = 0 := by
    intro z hmin hlt hpos
    have hc := T.cross_zero ha hmin hlt hpos
    have := T.common (a * z) z (a * z⁻¹)
    rw [T.shift_overlap ha, T.symm (a * z) z] at this
    omega
  by_cases hp : 0 < C b (a * b)
  · obtain ⟨hu, hv⟩ := hzero b hm hs hp
    omega
  · obtain ⟨hu, hv⟩ := hzero b⁻¹ hm' (by rwa [inv_inv, T.symm, T.inv]) (by omega)
    rw [inv_inv, T.symm] at hu
    rw [inv_inv, T.shift_symm ha hai] at hv
    omega

private def signs (b z : G) : Prop := z = b ∨ z = b⁻¹

theorem cost_pair (ha : L a = 0) (hai : a⁻¹ = a) (hD : ∀ d, d ∈ D ↔ d = 1 ∨ d = a)
    {f : G} (hd : d ∈ D) (hf : f ∈ D) (hz : signs b z) (hw : signs b x)
    (hne : d * z * (f * x) ∉ D) :
    C (d * z)⁻¹ (f * x) ≤ T.cost a b z⁻¹ ∧ C (d * z)⁻¹ (f * x) ≤ T.cost a b x := by
  have hzd : L d = 0 := ((hD d).mp hd).elim (fun e => e.symm ▸ T.one) (fun e => e.symm ▸ ha)
  have he : C (d * z)⁻¹ (f * x) = C z⁻¹ (f * x) := by
    unfold overlap
    rw [T.inv, T.left hzd, inv_inv, mul_assoc d z, T.left hzd, T.inv, inv_inv]
  rw [he]
  have hx : z * (f * x) ≠ 1 := by
    intro heq
    apply hne
    rwa [mul_assoc, heq, mul_one]
  unfold cost
  have h1 := T.symm b b⁻¹
  have h2 := T.shift_symm ha hai b b⁻¹
  rcases hz with rfl | rfl <;> rcases hw with rfl | rfl <;>
    rcases (hD _).mp hf with rfl | rfl <;>
    simp only [one_mul, inv_inv, inv_mul_cancel, mul_inv_cancel, ne_eq, not_true_eq_false] at hx ⊢
  all_goals omega

-- Write a reduced word as steps db or db⁻¹ (d in D = {1,a}) and a final element of D.
-- The two ends of each step point in opposite directions.
theorem elliptic_contradiction (height : G →* Multiplicative ℤ)
    (h0 : ∀ g, L g = 0 → height g = 1) (h1 : ∀ g, L g = 1 → height g ≠ 1)
    (hsq : ∀ g, L g = 0 → g ^ 2 = 1) (ha : L a = 0) (h : Bad a b)
    (hmiss : ∃ z, L z = 0 ∧ z ≠ 1 ∧ z ≠ a)
    (hm : ∀ p, L (p⁻¹ * a * p) = 0 → L b ≤ L (p⁻¹ * b * p)) : False := by
  have hasq : a * a = 1 := by simpa only [pow_two] using hsq _ ha
  have hai := inv_eq_of_mul_eq_one_right hasq
  have hb : height b ≠ 1 := by
    intro he
    have hne : L ⁅a, b⁆ ≠ 0 := fun hz => h.fail (hsq _ hz)
    obtain ⟨u, hu, _⟩ := T.descend (Nat.pos_of_ne_zero hne)
    exact h1 u hu (h.gen height.ker (h0 _ ha) he u)
  have strict (z : G) (hz : height z ≠ 1) : C z z⁻¹ < L z := by
    by_contra! hle
    obtain ⟨p, hp⟩ := T.midpoint height h0 h1 hle
    have := h0 _ hp
    apply hz
    simpa [mul_comm, mul_left_comm, mul_assoc] using this
  have hcross : C b (a * b⁻¹) < L b := by
    have hs := strict (a * b) (by simpa [h0 a ha] using hb)
    rw [T.left ha, mul_inv_rev] at hs
    have he : C (a * b) (b⁻¹ * a⁻¹) = C (a * b) b⁻¹ := by
      unfold overlap
      rw [T.right (T.inv_zero ha), ← mul_assoc, T.right (T.inv_zero ha)]
    rwa [he, T.symm, T.shift_symm ha hai] at hs
  have hsum := T.cost_sum hsq ha hai h hm (strict b hb) hcross
  let D : Subgroup G :=
    { carrier := {d | d = 1 ∨ d = a}
      one_mem' := .inl rfl
      mul_mem' := by
        rintro _ _ (rfl | rfl) (rfl | rfl) <;> simp [hasq]
      inv_mem' := by rintro _ (rfl | rfl) <;> simp [hai] }
  have hD (d : G) : d ∈ D ↔ d = 1 ∨ d = a := Iff.rfl
  have hd (d : G) (h : d ∈ D) : L d = 0 := by
    rcases (hD d).mp h with rfl | rfl
    · exact T.one
    · exact ha
  let S := fun u => ∃ d ∈ D, ∃ z, signs b z ∧ u = d * z
  have cap (d : G) (hd' : d ∈ D) {z : G} (hz : signs b z) :
      T.cost a b z + T.cost a b z⁻¹ < 2 * L (d * z) := by
    rw [T.left (hd _ hd')]
    rcases hz with rfl | rfl
    · exact hsum
    · rw [T.inv, inv_inv, add_comm]; exact hsum
  apply T.not_generate (D := D) (S := S) h.closure
  · have haD : a ∈ D := .inr rfl
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    rintro u (rfl | rfl)
    · exact ⟨.inl haD, .inl (D.inv_mem haD)⟩
    · exact ⟨.inr ⟨1, D.one_mem, _, .inl rfl, (one_mul _).symm⟩,
        .inr ⟨1, D.one_mem, _, .inr rfl, (one_mul _).symm⟩⟩
  · rintro d hd' _ ⟨e, he, z, hz, rfl⟩
    exact ⟨_, D.mul_mem hd' he, z, hz, (mul_assoc _ _ _).symm⟩
  · exact hd
  · simpa only [hD, not_or] using hmiss
  · rintro _ ⟨d, hd', z, hz, rfl⟩
    have := cap d hd' hz
    omega
  · rintro _ _ ⟨d, hd', z, hz, rfl⟩ ⟨e, he, w, hw, rfl⟩ hne
    have := T.cost_pair ha hai hD hd' he hz hw hne
    have := cap d hd' hz
    have := cap e he hw
    omega
  · rintro _ _ _ ⟨d, hd', z, hz, rfl⟩ ⟨e, he, w, hw, rfl⟩ ⟨f, hf, u, hu, rfl⟩ hne hne'
    have := (T.cost_pair ha hai hD hd' he hz hw hne).2
    have := (T.cost_pair ha hai hD he hf hw hu hne').1
    have := cap e he hw
    omega

/-- If a tree length admits an integer height constant on vertices and changing on edges,
and its length-zero subgroup has exponent two and more than two elements, then the
commutator of any generating pair has square one. -/
public theorem commutator_sq (height : G →* Multiplicative ℤ)
    (h0 : ∀ g, L g = 0 → height g = 1) (h1 : ∀ g, L g = 1 → height g ≠ 1)
    (hsq : ∀ g, L g = 0 → g ^ 2 = 1)
    (hlarge : ∀ a, L a = 0 → ∃ z, L z = 0 ∧ z ≠ 1 ∧ z ≠ a)
    (hgen : Subgroup.closure {x, y} = ⊤) : ⁅x, y⁆ ^ 2 = 1 := by
  classical
  by_contra hne
  have h : Bad x y := by
    refine ⟨fun H hx hy z => ?_, hne⟩
    have hle : Subgroup.closure {x, y} ≤ H := (Subgroup.closure_le H).2
      (Set.pair_subset_iff.mpr ⟨hx, hy⟩)
    exact hle (by rw [hgen]; trivial)
  obtain ⟨z, hz, hne', _⟩ := hlarge 1 T.one
  obtain ⟨u, v, huv, hu⟩ := T.has_elliptic height h0 h1 ⟨z, hz, hne'⟩ h
  have hex : ∃ n, ∃ a b, Bad a b ∧ L a = 0 ∧ L b = n := ⟨_, _, _, huv, hu, rfl⟩
  obtain ⟨a, b, hab, ha, hb⟩ := Nat.find_spec hex
  exact T.elliptic_contradiction height h0 h1 hsq ha hab (hlarge a ha) fun p hp =>
    hb.trans_le (Nat.find_min' hex ⟨_, _, hab.conjugate p, hp, rfl⟩)

end TreeLength
