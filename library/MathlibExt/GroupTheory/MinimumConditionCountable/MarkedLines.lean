/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.MinimumConditionCountable.TwoFamilies

/-!
# Periodic geodesics with distinguishable turns

Periodic geodesics with separated angular data and bounded intersections of translates.
-/

/-! ## Geodesics marked by large turns -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net
open scoped ENNReal

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {b : G} {p x y z : I}

namespace Net

/-- The angle at `p` is at most `n` times the bypass bound. -/
@[expose]
public def Narrow (X : Net I) (p x y : I) (n : ℕ) := X.angle p x y ≤ ↑(n * X.angleBound : ℕ)

/-- The bound on an angle is unchanged by reversing its endpoints. -/
public theorem Narrow.flip {n : ℕ} (h : X.Narrow p x y n) : X.Narrow p y x n := by
  unfold Narrow
  rw [X.angle_symm]; exact h

/-- Bounds on two angles add through an intermediate point different from the centre. -/
public theorem Narrow.trans {n m : ℕ} (h : X.Narrow p x y n) (h' : X.Narrow p y z m) (hy : y ≠ p) :
    X.Narrow p x z (n+m) := by
  unfold Narrow
  rw [add_mul, Nat.cast_add]
  exact (X.angle_tri hy x z).trans (add_le_add h h')

private theorem Narrow.move {n : ℕ} (h : X.Narrow p x y n) (hi : X.Isometric G) (g : G) :
    X.Narrow (g • p) (g • x) (g • y) n := by
  unfold Narrow
  rw [angle_move hi]; exact h

private theorem Narrow.mono {n m : ℕ} (h : X.Narrow p x y n) (hle : n ≤ m) : X.Narrow p x y m :=
  le_trans h (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hle))

private theorem narrow (hx : x ≠ p) (hy : y ≠ p) (h : X.D x y < X.D x p + X.D p y) :
    X.Narrow p x y 1 := by
  unfold Narrow
  rw [one_mul]; exact X.angle_bypass hx hy h

private theorem Narrow.between (hx : x ≠ p) (hy : y ≠ p) (h : ¬X.Narrow p x y 1) :
    X.Between x p y :=
  le_antisymm (X.tri x p y) (le_of_not_gt (fun ht => h (narrow hx hy ht)))

private theorem Narrow.mandatory (hx : x ≠ p) (hy : y ≠ p) (h : ¬X.Narrow p x y 2)
    (hz : X.Between x z y) (he : X.D x z = X.D x p) : z = p := by
  apply X.mandatory hx hy _ hz he
  unfold Narrow at h
  rw [two_mul] at h
  exact lt_of_not_ge h

end Net

/-- A periodic sequence of distinct consecutive marks with bounded gaps and large turns. -/
public structure Spine (X : Net I) (b : G) where
  /-- The sequence of marked vertices. -/
  v : ℤ → I
  /-- The number of marks in a period. -/
  N : ℕ
  /-- Each period contains at least one mark. -/
  pos : 0 < N
  /-- Shifting by `N` marks acts by `b`. -/
  period : ∀ i : ℤ, v (i + N) = b • v i
  /-- The maximum allowed distance between consecutive marks. -/
  D : ℕ
  /-- Successive marked vertices are distinct and at distance at most `D`. -/
  step : ∀ i : ℤ, 0 < X.D (v i) (v (i+1)) ∧ X.D (v i) (v (i+1)) ≤ D
  /-- Each local angle exceeds twelve times the bypass bound. -/
  sharp : ∀ i : ℤ, ¬ X.Narrow (v i) (v (i-1)) (v (i+1)) 12

namespace Spine

variable (P : Spine X b)

private theorem next (i : ℤ) : P.v (i+1) ≠ P.v i := by
  intro e
  have h := (P.step i).1
  rw [e, X.self] at h
  omega

private theorem prev (i : ℤ) : P.v (i-1) ≠ P.v i := by simpa using (P.next (i-1)).symm

private theorem forwards {i : ℤ} {motive : (j : ℤ) → i ≤ j → Prop}
    (base : motive i le_rfl) (succ : ∀ j, ∀ hj : i ≤ j, motive j hj → motive (j+1) (by omega))
    (j : ℤ) (h : i ≤ j) : motive j h := by
  have aux (n : ℕ) : motive (i + n) (by omega) := by
    induction n with
    | zero => simpa using base
    | succ n ih => simpa [add_assoc] using succ (i+n) (by omega) ih
  have he : j = i + (j-i).toNat := by omega
  have hm := aux (j-i).toNat
  generalize hn : (j-i).toNat = n at he hm
  subst j
  exact hm

private theorem advance (i j : ℤ) (h : i ≤ j) : X.Between (P.v i) (P.v j) (P.v (j+1)) ∧
    (j-i).toNat ≤ X.D (P.v i) (P.v j) := by
  induction j, h using forwards with
  | base => simp [Between, X.self]
  | succ j hj ih =>
    have h0 := ih.1
    unfold Between at h0
    have h1 := (P.step j).1
    have h2 := ih.2
    have hn : P.v i ≠ P.v (j+1) := fun he => by rw [he,X.self] at h0; omega
    refine ⟨Narrow.between hn (P.next _) ?_, by omega⟩
    have ha := narrow (X := X) (P.next j).symm hn (by
      rw [X.symm (P.v j) (P.v i), X.symm (P.v (j+1)) (P.v i)]
      omega)
    intro he
    apply P.sharp (j+1)
    rw [add_sub_cancel_right]
    exact (ha.trans he hn).mono (by decide)

private theorem straight (i j k : ℤ) (hij : i ≤ j) (hjk : j ≤ k) :
    X.Between (P.v i) (P.v j) (P.v k) := by
  induction k, hjk using forwards with
  | base => simp [Between, X.self]
  | succ k hk ih =>
    have h1 := (P.advance i k (hij.trans hk)).1
    have h2 := (P.advance j k hk).1
    unfold Between at *
    omega

private theorem distance (i j : ℤ) : (i-j).natAbs ≤ X.D (P.v i) (P.v j) := by
  rcases le_total i j with h | h
  · have := (P.advance _ _ h).2; omega
  · rw [X.symm]; have := (P.advance _ _ h).2; omega

private theorem distinct {i j : ℤ} (h : i ≠ j) : P.v i ≠ P.v j := by
  intro e
  have ht := P.distance i j
  rw [e,X.self] at ht
  omega

private theorem left {i j : ℤ} (h : i < j) : X.Narrow (P.v j) (P.v (j-1)) (P.v i) 1 := by
  have ht := P.straight i (j-1) j (by omega) (by omega)
  have hn := P.distinct h.ne
  have h1 := X.pos (P.prev j)
  apply narrow (P.prev j) hn
  unfold Between at ht
  rw [X.symm (P.v (j-1)) (P.v i), X.symm (P.v j) (P.v i)]
  omega

private theorem right {i j : ℤ} (h : i < j) : X.Narrow (P.v i) (P.v (i+1)) (P.v j) 1 := by
  have ht := P.straight i (i+1) j (by omega) (by omega)
  have hn := P.distinct h.ne'
  have h1 := X.pos (P.next i)
  apply narrow (P.next i) hn
  unfold Between at ht
  rw [X.symm (P.v i) (P.v (i+1))] at ht
  omega

private theorem strong {i j k : ℤ} (h : i < j) (h' : j < k) : ¬ X.Narrow (P.v j)
    (P.v i) (P.v k) 10 := by
  intro he
  exact P.sharp j (((P.left h).trans he (P.distinct h.ne)).trans (P.right h').flip
    (P.distinct h'.ne'))

end Spine
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Reading the turn at a pivot from a second marked geodesic -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {b : G} {p x y z : I}

namespace Net

/-- Two direction pairs agree within three bypass bounds, possibly after reversal. -/
@[expose] public def Match (X : Net I) (p a b x y : I) :=
  (X.Narrow p a x 3 ∧ X.Narrow p b y 3) ∨ (X.Narrow p b x 3 ∧ X.Narrow p a y 3)

/-- Isometric group actions preserve matches of pairs of directions. -/
public theorem Match.move {a b : I} (h : X.Match p a b x y) (hi : X.Isometric G) (g : G) :
    X.Match (g • p) (g • a) (g • b) (g • x) (g • y) :=
  h.imp (fun e => ⟨e.1.move hi g, e.2.move hi g⟩) (fun e => ⟨e.1.move hi g, e.2.move hi g⟩)

/-- If `(a, b)` and `(x, y)` match at `p`, neither `x` nor `y` equals `p`, and the angle between
`a` and `b` at `p` exceeds twelve times the bypass bound, then the angle between `x` and `y` at `p`
exceeds twice that bound. -/
public theorem Match.apart {a b : I} (h : X.Match p a b x y) (hx : x ≠ p) (hy : y ≠ p)
    (hh : ¬ X.Narrow p a b 12) : ¬ X.Narrow p x y 2 := by
  intro he
  apply hh
  rcases h with ⟨h1,h2⟩ | ⟨h1,h2⟩
  · exact ((h1.trans he hx).trans h2.flip hy).mono (by decide)
  · exact ((h2.trans he.flip hy).trans h1.flip hx).mono (by decide)

private theorem side_near (hx : x ≠ p) (hy : y ≠ p) (h : X.D x y ≤ X.D x p) : X.Narrow p x y 1 :=
  narrow hx hy (lt_of_le_of_lt h (Nat.lt_add_of_pos_right (X.pos hy.symm)))

end Net

namespace Spine

variable (P : Spine X b)

/-- Marks cannot match translated gap interiors and match marks only at equal residues. -/
public structure Coded (P : Spine X b) : Prop where
  /-- A mark never matches the two ends of a translated gap away from both endpoints. -/
  gap : ∀ i j : ℤ, ∀ g : G, g • P.v j ≠ P.v i → g • P.v (j+1) ≠ P.v i →
    ¬ X.Match (P.v i) (P.v (i-1)) (P.v (i+1)) (g • P.v j) (g • P.v (j+1))
  /-- Matching a translated mark forces equality of the indices modulo the period. -/
  mark : ∀ i j : ℤ, ∀ g : G, g • P.v j = P.v i →
    X.Match (P.v i) (P.v (i-1)) (P.v (i+1)) (g • P.v (j-1)) (g • P.v (j+1)) →
      ∃ k : ℤ, i = j + k * P.N

private theorem bracket (g : G) (l r : ℤ) (hl : l ≤ r)
    (hy : p ≠ g • P.v r) (ht : X.Between (g • P.v l) p (g • P.v r)) :
    ∃ j, l ≤ j ∧ j < r ∧ X.D (g • P.v l) (g • P.v j) ≤ X.D (g • P.v l) p ∧
      X.D (g • P.v l) p < X.D (g • P.v l) (g • P.v (j+1)) := by
  let S := {j : ℤ | l ≤ j ∧ j ≤ r ∧ X.D (g • P.v l) (g • P.v j) ≤ X.D (g • P.v l) p}
  have hf : S.Finite := (Set.finite_Icc l r).subset (fun _ h => ⟨h.1,h.2.1⟩)
  have hm : l ∈ S := ⟨le_rfl, hl, by rw [X.self]; omega⟩
  obtain ⟨j, hj, hmax⟩ := hf.exists_maximal ⟨l,hm⟩
  obtain ⟨h1,h2,h3⟩ := hj
  have h4 : j < r := by
    by_contra! h
    have he : j = r := by omega
    rw [he] at h3
    have := X.pos hy
    unfold Between at ht
    omega
  refine ⟨j,h1,h4,h3,lt_of_not_ge fun e => ?_⟩
  have := hmax (y := j+1) ⟨by omega, by omega, e⟩ (by omega)
  omega

private theorem span (hi : X.Isometric G) (g : G) (l r : ℤ) (hl : l ≤ r)
    (hx : p ≠ g • P.v l) (hy : p ≠ g • P.v r) (ht : X.Between (g • P.v l) p (g • P.v r)) :
    ∃ j, X.Narrow p (g • P.v r) (g • P.v (j+1)) 1 ∧ g • P.v (j+1) ≠ p ∧
      ((g • P.v j = p ∧ X.Narrow p (g • P.v l) (g • P.v (j-1)) 1) ∨
        (g • P.v j ≠ p ∧ X.Narrow p (g • P.v l) (g • P.v j) 1)) := by
  obtain ⟨j,hj,hj',h1,h2⟩ := P.bracket g l r hl hy ht
  have hn : g • P.v (j+1) ≠ p := by intro e; rw [e] at h2; omega
  refine ⟨j, side_near hy.symm hn ?_, hn, ?_⟩
  · have hs := P.straight l (j+1) r (by omega) (by omega)
    unfold Between at ht hs
    rw [X.symm (g • P.v r) p, X.symm (g • P.v r), hi]
    rw [hi] at h2 ht
    omega
  · by_cases he : g • P.v j = p
    · have hjl : l < j := lt_of_le_of_ne hj (by rintro rfl; exact hx he.symm)
      have h := (P.left hjl).flip.move hi g
      rw [he] at h
      exact Or.inl ⟨he,h⟩
    exact Or.inr ⟨he,side_near hx.symm he h1⟩

variable {P}

private theorem Coded.read (hc : P.Coded) (hi : X.Isometric G) {g : G} {i l r : ℤ} (hl : l ≤ r)
    (hx : P.v i ≠ g • P.v l) (hy : P.v i ≠ g • P.v r)
    (hm : (X.Narrow (P.v i) (P.v (i - 1)) (g • P.v l) 2 ∧
           X.Narrow (P.v i) (P.v (i + 1)) (g • P.v r) 2) ∨
          (X.Narrow (P.v i) (P.v (i + 1)) (g • P.v l) 2 ∧
           X.Narrow (P.v i) (P.v (i - 1)) (g • P.v r) 2)) :
    ∃ j : ℤ, g • P.v j = P.v i ∧ ∃ k : ℤ, i = j + k * P.N := by
  have hm' : X.Match (P.v i) (P.v (i-1)) (P.v (i+1)) (g • P.v l) (g • P.v r) :=
    hm.imp (fun h => ⟨h.1.mono (by decide),h.2.mono (by decide)⟩)
      (fun h => ⟨h.1.mono (by decide),h.2.mono (by decide)⟩)
  have ht := Narrow.between hx.symm hy.symm (fun h => hm'.apart hx.symm hy.symm (P.sharp i)
    (h.mono (by decide)))
  obtain ⟨j, h2, hn, he⟩ := P.span hi g l r hl hx hy ht
  have match' (k : ℤ) (h1 : X.Narrow (P.v i) (g • P.v l) (g • P.v k) 1) :
      X.Match (P.v i) (P.v (i-1)) (P.v (i+1)) (g • P.v k) (g • P.v (j+1)) :=
    hm.imp (fun h => ⟨h.1.trans h1 hx.symm,h.2.trans h2 hy.symm⟩)
      (fun h => ⟨h.1.trans h1 hx.symm,h.2.trans h2 hy.symm⟩)
  rcases he with ⟨he, h1⟩ | ⟨he,h1⟩
  · exact ⟨j,he,hc.mark _ _ _ he (match' _ h1)⟩
  exact False.elim (hc.gap i j g he hn (match' _ h1))

end Spine
end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

/-! ## Two consecutive marks determine the translation -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Spine

open Net Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {b g : G} {P : Spine X b}
  {i j k l t : ℤ} {r : ℕ}

private theorem translate (P : Spine X b) (i k : ℤ) : P.v (i + k * P.N) = b ^ k • P.v i := by
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [add_mul, one_mul, ← add_assoc, P.period, ih, add_comm (k : ℤ), zpow_add, zpow_one, mul_smul]
  | pred k ih =>
    apply smul_left_cancel b
    rw [← P.period, show i + (-(k : ℤ) - 1) * P.N + P.N = i + -(k : ℤ) * P.N by ring,
      ih, ← mul_smul, show b * b ^ (-(k : ℤ) - 1) = b ^ (-(k : ℤ)) by
        rw [zpow_sub_one]; group]

private theorem upper (P : Spine X b) (i j : ℤ) (h : i ≤ j) :
    X.D (P.v i) (P.v j) ≤ (j-i).toNat * P.D := by
  induction j, h using forwards with
  | base => simp [X.self]
  | succ j hj ih =>
    rw [show (j+1-i).toNat = (j-i).toNat + 1 by omega, Nat.succ_mul]
    exact (X.tri _ (P.v j) _).trans (Nat.add_le_add ih (P.step _).2)

private theorem sync (hi : X.Isometric G) (hf : FreePairs G I) (hN : P.D + 1 < P.N)
    (h1 : g • P.v j = P.v i) (h2 : g • P.v l = P.v (i + 1))
    (he1 : i = j + k * P.N) (he2 : i + 1 = l + t * P.N) : g ∈ Subgroup.zpowers b := by
  have hle := P.distance j l
  rw [← hi g, h1, h2] at hle
  have h3 := hle.trans (P.step i).2
  have he : k = t := by
    by_contra h
    have h4 : (k-t) * P.N = l - j - 1 := by rw [sub_mul]; omega
    have h5 : P.N ≤ ((k-t) * P.N).natAbs := by
      rw [Int.natAbs_mul, Int.natAbs_natCast]
      exact Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr (sub_ne_zero.mpr h))
    rw [h4] at h5
    omega
  subst t
  have h6 : b ^ k • P.v j = P.v i := by rw [← P.translate, ← he1]
  have h7 : b ^ k • P.v l = P.v (i+1) := by rw [← P.translate, ← he2]
  have h8 : g * (b ^ k)⁻¹ = 1 := by
    apply hf _ _ _ (P.next i)
    · rw [mul_smul, ← h7, inv_smul_smul, h2, h7]
    · rw [mul_smul, ← h6, inv_smul_smul, h1, h6]
  exact Subgroup.mem_zpowers_iff.mpr ⟨k, (mul_inv_eq_one.mp h8).symm⟩

private theorem Coded.inner (hc : P.Coded) (hi : X.Isometric G)
    (h1 : X.D (P.v i) (g • P.v k) ≤ r) (h2 : X.D (P.v j) (g • P.v l) ≤ r)
    (hli : i + r < t) (hlj : t + r < j) :
    ∃ u : ℤ, g • P.v u = P.v t ∧ ∃ n : ℤ, t = u + n * P.N := by
  have hx := P.distance i t
  have hy := P.distance j t
  have hn : P.v t ≠ g • P.v k := fun e => by rw [e] at hx; omega
  have hm : P.v t ≠ g • P.v l := fun e => by rw [e] at hy; omega
  have hlt : i < t := by omega
  have hrt : t < j := by omega
  have ha := (P.left hlt).trans (side_near (P.distinct hlt.ne) hn.symm (h1.trans (by omega)))
    (P.distinct hlt.ne)
  have hb := (P.right hrt).trans (side_near (P.distinct hrt.ne') hm.symm (h2.trans (by omega)))
    (P.distinct hrt.ne')
  rcases le_total k l with h | h
  · exact hc.read hi h hn hm (Or.inl ⟨ha,hb⟩)
  · exact hc.read hi h hm hn (Or.inr ⟨hb,ha⟩)

private theorem Coded.bound (hc : P.Coded) (hi : X.Isometric G) (hf : FreePairs G I)
    (hN : P.D + 1 < P.N) (hg : g ∉ Subgroup.zpowers b)
    (h1 : X.D (P.v i) (g • P.v k) ≤ r) (h2 : X.D (P.v j) (g • P.v l) ≤ r) :
    X.D (P.v i) (P.v j) ≤ (2 * r + 3) * P.D := by
  wlog h : i ≤ j generalizing i j k l
  · rw [X.symm]
    exact this h2 h1 (by omega)
  by_cases he : j ≤ i + 2 * r + 3
  · exact (P.upper _ _ h).trans (Nat.mul_le_mul_right P.D (by omega))
  let t := i + r + 1
  obtain ⟨u, hu, n, hn⟩ := hc.inner hi h1 h2 (t := t) (by unfold t; omega) (by unfold t; omega)
  obtain ⟨v, hv, m, hm⟩ := hc.inner hi h1 h2 (t := t+1) (by unfold t; omega) (by unfold t; omega)
  exact False.elim (hg (sync hi hf hN hu hv hn hm))

/- Diameter bound for the part of one line close to a different translate. -/
private def cost (D r : ℕ) := (2 * (r + 2 * D) + 3) * D + 2 * D

private theorem Coded.strip_bound (hc : P.Coded) (hi : X.Isometric G) (hf : FreePairs G I)
    (hN : P.D + 1 < P.N) {T : Strip X b} (ht : ∀ x ∈ T.S, ∃ i, X.D x (P.v i) ≤ P.D)
    (r : ℕ) : T.Bounded r (cost P.D r) := by
  intro g hg x hx y hy u hu v hv h1 h2
  obtain ⟨i,hi'⟩ := ht x hx
  obtain ⟨j,hj⟩ := ht y hy
  obtain ⟨k,hk⟩ := ht u hu
  obtain ⟨l,hl⟩ := ht v hv
  have near {x u : I} {i k : ℤ} (h : X.D x (g • u) ≤ r) (ha : X.D x (P.v i) ≤ P.D)
      (hb : X.D u (P.v k) ≤ P.D) : X.D (P.v i) (g • P.v k) ≤ r + 2 * P.D := by
    have h3 := X.tri (P.v i) x (g • P.v k)
    have h4 := X.tri x (g • u) (g • P.v k)
    rw [hi] at h4
    rw [X.symm _ x] at h3
    omega
  have h3 := hc.bound hi hf hN hg (near h1 hi' hk) (near h2 hj hl)
  have h4 := X.tri x (P.v i) y
  have h5 := X.tri (P.v i) (P.v j) y
  rw [X.symm (P.v j) y] at h5
  unfold cost
  omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Spine

/-! ## Interpolating a marked geodesic -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Spine

open Net Rotations.System

variable {I G : Type} [Group G] [MulAction G I] {X : Net I} {b : G} (P : Spine X b)

private def length := X.D (P.v 0) (P.v P.N)

private theorem long : P.N ≤ P.length := by
  simpa [length] using (P.advance 0 P.N (by omega)).2

private theorem scale (hi : X.Isometric G) (n : ℕ) : X.disp b (P.v 0) n = n * P.length := by
  induction n with
  | zero => simp [disp, X.self]
  | succ n ih =>
    have h := P.straight 0 (n * (P.N : ℤ)) (P.N + (n : ℤ) * P.N) (by positivity) (by omega)
    have h1 : P.v ((n : ℤ)*P.N) = b ^ n • P.v 0 := by simpa using P.translate 0 n
    unfold Between at h
    rw [P.translate, h1, zpow_natCast, hi] at h
    rw [disp, pow_succ, mul_smul, ← P.period, zero_add, Nat.succ_mul, ← ih]
    exact h

private theorem powers_step (hi : X.Isometric G) (i j : ℤ) :
    X.D (P.v (i * P.N)) (P.v (j * P.N)) = (i-j).natAbs * P.length := by
  wlog h : i ≤ j generalizing i j
  · rw [X.symm, show (i-j).natAbs = (j-i).natAbs by omega]; exact this j i (by omega)
  have ht (k : ℤ) : P.v (k * P.N) = b ^ k • P.v 0 := by simpa using P.translate 0 k
  rw [ht, ht, gap_int hi b _ h, P.scale hi]
  congr 1
  omega

private theorem near (i j : ℤ) (h : i ≤ j) {z : I} (hz : X.Between (P.v i) z (P.v j)) :
    ∃ k, X.D z (P.v k) ≤ P.D := by
  by_cases he : z = P.v j
  · exact ⟨j, by rw [he,X.self]; omega⟩
  let S := {k : ℤ | i ≤ k ∧ k ≤ j ∧ X.D (P.v i) (P.v k) ≤ X.D (P.v i) z}
  have hf : S.Finite := (Set.finite_Icc i j).subset fun _ ha => ⟨ha.1,ha.2.1⟩
  obtain ⟨k, ⟨hki,hkj,hk⟩, hmax⟩ := hf.exists_maximal
    ⟨i, le_rfl, h, by rw [X.self]; omega⟩
  have hkj' : k < j := by
    by_contra! hh
    rw [show k = j by omega] at hk
    have := X.pos he
    unfold Between at hz
    omega
  have hnext : X.D (P.v i) z < X.D (P.v i) (P.v (k+1)) := by
    by_contra! hh
    have := hmax (y := k+1) ⟨by omega, by omega, hh⟩ (by omega)
    omega
  have hstep := (P.step k).2
  have hdist := X.tri (P.v i) (P.v k) (P.v (k+1))
  refine ⟨k, ?_⟩
  rcases hki.eq_or_lt with h0 | h0
  · subst k
    rw [X.self] at hdist
    rw [X.symm]; omega
  obtain ⟨w, hw, hw'⟩ := X.part _ _ hk
  have h1 := X.tri w z (P.v j)
  have h2 := X.tri (P.v i) w (P.v j)
  have hwj : X.Between (P.v i) w (P.v j) := by unfold Between at hz ⊢; omega
  have e := Narrow.mandatory (P.distinct h0.ne) (P.distinct hkj'.ne')
    (fun hm => P.strong h0 hkj' (hm.mono (by decide))) hwj hw
  subst w
  rw [X.symm]; omega

/- An integer path whose end-to-end distance attains its parameter length on arbitrarily
large intervals is a geodesic. -/
private theorem isometry {Q : Periodic X b} {L : ℕ} (hL : 0 < L)
    (hs : ∀ i j : ℤ, X.D (Q.v (i * L)) (Q.v (j * L)) = (i-j).natAbs * L)
    (i j : ℤ) (hij : i ≤ j) : X.D (Q.v i) (Q.v j) = (j-i).toNat := by
  let l : ℤ := -(i.natAbs : ℤ)
  let r : ℤ := j.natAbs
  have h1 : l * L ≤ i := by
    have hm := Nat.le_mul_of_pos_right i.natAbs hL
    unfold l
    rw [neg_mul, ← Nat.cast_mul]
    omega
  have h2 : j ≤ r * L := by
    have hm := Nat.le_mul_of_pos_right j.natAbs hL
    unfold r
    rw [← Nat.cast_mul]
    omega
  have h3 := Q.upper _ _ h1
  have h4 := Q.upper _ _ h2
  have h5 := Q.upper _ _ hij
  have h6 := X.tri (Q.v (l*L)) (Q.v i) (Q.v (r*L))
  have h7 := X.tri (Q.v i) (Q.v j) (Q.v (r*L))
  have he : ((l-r).natAbs * L : ℕ) = (l*L-r*L).natAbs := by
    rw [← sub_mul, Int.natAbs_mul, Int.natAbs_natCast]
  rw [hs, he] at h6
  omega

private theorem fill (hi : X.Isometric G) : ∃ Q : Periodic X b, Q.c = 0 ∧
    ∀ x ∈ Set.range Q.v, ∃ i, X.D x (P.v i) ≤ P.D := by
  have hn := P.pos.trans_le P.long
  have he : X.D (P.v 0) (b • P.v 0) = P.length := by rw [← P.period, zero_add]; rfl
  obtain ⟨v,h0,h1,h2⟩ := X.walk (P.v 0) (b • P.v 0)
  rw [he] at h1 h2
  let T : Tile X b (P.v 0) := ⟨_, hn, v, h0, h1, h2⟩
  have ht : X.Travels b (P.v 0) 1 := by
    constructor
    · intro n; rw [P.scale hi, one_mul]; exact Nat.le_succ_of_le (Nat.le_mul_of_pos_right _ hn)
    · intro n m; rw [P.scale hi, P.scale hi, P.scale hi, add_mul]; omega
  obtain ⟨Q,hQ,-⟩ := T.travel hi ht
  have index (k : ℤ) : Q.v (k * P.length) = P.v (k * P.N) := by
    rw [hQ]
    have h3 := T.at_index k T.pos
    rw [T.first, Nat.cast_zero, zero_add] at h3
    simpa only [zero_add] using h3.trans (P.translate 0 k).symm
  have hs (i j : ℤ) : X.D (Q.v (i * P.length)) (Q.v (j * P.length)) =
      (i-j).natAbs * P.length := by rw [index, index, P.powers_step hi]
  have hdist := isometry hn hs
  refine ⟨{ Q with c := 0, excess := ?_ }, rfl, ?_⟩
  · intro i j k hij hjk
    rw [hdist i j hij, hdist j k hjk, hdist i k (hij.trans hjk)]
    omega
  · rintro _ ⟨i,rfl⟩
    change ∃ j, X.D (Q.v i) (P.v j) ≤ P.D
    let l := i / (P.length : ℤ)
    have hl : l * P.length ≤ i := Int.ediv_mul_le _ (by omega)
    have hr : i ≤ (l+1) * P.length := by
      have h3 := Int.emod_add_mul_ediv i P.length
      have h4 := Int.emod_lt_of_pos i (show 0 < (P.length : ℤ) by omega)
      rw [add_mul, one_mul, mul_comm l]
      unfold l
      omega
    apply P.near (l * P.N) ((l+1)*P.N) (by rw [add_mul,one_mul]; omega)
    unfold Between
    rw [← index, ← index, hdist _ _ (hl.trans hr), hdist _ _ hl, hdist _ _ hr]
    omega

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations.Spine

/-! ## The pair move from a sufficiently long marked geodesic -/

namespace MathlibExt.GroupTheory.MinimumConditionCountable.Rotations

open Net Rotations.System

variable {I H G : Type} [Group H] [Group G] [MulAction G I] {X : Net I}
  {f : H →* G} {a b t z : G} {A : Subgroup G}

namespace Spine

/- The required number of marks depends only on the maximal spacing and the old geometry. -/
private def size (X : Net I) (D : ℕ) :=
  let r := X.δ + 4 * X.δ
  Cone.need X X.δ (cost D (2 * r) + 2 * r) + 3 * D + 2

private theorem shift_distance (P : Spine X b) (hi : X.Isometric G) (x : I)
    (hx : ∃ i, X.D x (P.v i) ≤ P.D) {g : G} (hg : g ∈ Subgroup.zpowers b) (hn : g ≠ 1) :
    P.N ≤ X.D x (g • x) + 2 * P.D := by
  obtain ⟨k,rfl⟩ := Subgroup.mem_zpowers_iff.mp hg
  have hk : k ≠ 0 := by rintro rfl; simp at hn
  obtain ⟨i,hi'⟩ := hx
  have h1 := P.distance (i + k * P.N) i
  rw [add_sub_cancel_left, Int.natAbs_mul, Int.natAbs_natCast, P.translate] at h1
  have h2 := X.tri (b ^ k • P.v i) (b ^ k • x) (P.v i)
  have h3 := X.tri (b ^ k • x) x (P.v i)
  rw [hi, X.symm (P.v i) x] at h2
  rw [X.symm (b ^ k • x) x] at h3
  have := Nat.le_mul_of_pos_left P.N (Int.natAbs_pos.mpr hk)
  omega

private theorem Coded.double {C : Cusp f t a} {P : Spine C.X b} (hc : P.Coded)
    (hs : size C.X P.D ≤ P.N) : Nonempty (Double C b) := by
  let r := C.X.δ + 4 * C.X.δ
  let m := cost P.D (2 * r) + 2 * r
  change Cone.need C.X C.X.δ m + 3 * P.D + 2 ≤ P.N at hs
  obtain ⟨Q,h0,hq⟩ := P.fill C.iso
  let T := Q.strip C.iso C.free
  have hb (u : ℕ) : T.Bounded u (cost P.D u) := hc.strip_bound C.iso C.free (by omega) hq u
  have hv : T.Convex C.X.δ := by
    have ht : T.Convex (Q.c + C.X.δ) := Q.convex
    rwa [h0,zero_add] at ht
  refine ⟨⟨T, Q.runs, fun u => ⟨_,hb u⟩, Q.joined, _, hv, m, (hb (2 * r)).overlap, ?_⟩⟩
  intro g hg hn x hx
  have hh := P.shift_distance C.iso x (hq x hx) hg hn
  omega

end Spine

namespace Access

variable (E : Access f t A z)

private theorem infinite_generator : ¬ IsOfFinOrder E.a := by
  intro h
  have hf : Finite (Subgroup.zpowers E.a) := h.finite_zpowers
  apply E.infinite
  apply (Set.toFinite (Subgroup.zpowers E.a : Set G)).subset
  rintro g ⟨-,hg⟩
  change g ∈ Subgroup.zpowers E.a
  rw [← E.C.axis, MulAction.mem_stabilizer_iff]
  exact hg

/-- Every positive period occurs on a coded spine in `zA` with one common spacing bound. -/
@[expose] public def Codes : Prop := ∃ D : ℕ, ∀ N : ℕ, 0 < N → ∃ b : G, z⁻¹ * b ∈ A ∧
  ∃ P : Spine E.C.X b, P.D = D ∧ P.N = N ∧ P.Coded

private theorem move (hc : E.Codes) : ∃ (d : Plan f t) (w : G), w ∈ A ∧ z / w ∈ d.s.kernel := by
  obtain ⟨D,hD⟩ := hc
  obtain ⟨b,hb,P,h1,h2,h3⟩ := hD (Spine.size E.C.X D + 1) (Nat.succ_pos _)
  obtain ⟨d⟩ := h3.double (C := E.C) (by rw [h1,h2]; omega)
  obtain ⟨d,hd⟩ := d.move E.fine E.infinite_generator
  exact ⟨d, (z⁻¹ * b)⁻¹, A.inv_mem hb, by rwa [div_eq_mul_inv, inv_inv, mul_inv_cancel_left]⟩

end Access

/-- If `H` has the minimum condition on subgroups and no involutions, and every access over `H`
admits codes, then `Pairs H` holds. -/
public theorem pairs_of_codes (hw : WellFoundedLT (Subgroup H)) (ho : NoInv H)
    (hc : ∀ {G : Type} [Group G] {f : H →* G} {t z : G} {A : Subgroup G},
      ∀ E : Access f t A z, E.Codes) : Pairs H := by
  intro s d x y z _ hn hp _
  let A := Subgroup.closure ({x,y} : Set s.G)
  have hx : x ∈ A := Subgroup.subset_closure (by simp)
  have hy : y ∈ A := Subgroup.subset_closure (by simp)
  obtain ⟨E⟩ := d.access hw ho hx hy hn hp z
  exact E.move (hc E)

end MathlibExt.GroupTheory.MinimumConditionCountable.Rotations
