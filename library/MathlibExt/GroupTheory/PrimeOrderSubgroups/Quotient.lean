/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.PrimeOrderSubgroups.Projection

/-!
# Small cancellation quotients of hyperbolic groups are hyperbolic

The length of an element of a quotient `G ⧸ N` is the least length of its representatives
(`Len.quot`). The structure `SCR` adds to the small cancellation conditions `SC` that `B` looks
like a line on which `R₀` acts by translations of length about `L`. The main result, `SCR.hyp`,
says that if `G` is hyperbolic, then so is its quotient by the normal closure of `R₀`.

## Proof outline

Lift the sides of a geodesic quadrilateral of the quotient to `G`, one after the other. The lifted
path ends at the translate of its starting point by an element `n` of the normal closure. More
generally, allow corners which are cut along a translate of `B` (`Quad`), and argue by induction on
the total length of the sides (`quad_fp`).

If `n = 1`, the four-point condition of `G` gives that of the quotient. If `n ≠ 1`, the
Greendlinger lemma `SC.gl` gives a translate of `B` which the path follows for a length of almost
`L`. When this translate is close to two opposite sides, these sides are at distance about `L / 2`
in the quotient, because `R₀` translates by `L`, and the four-point condition follows (`opp`).
Otherwise it is close to only two adjacent sides, and the corner between them can be cut more
deeply, which shortens the sides (`cut12`, and `cut41` for the corner at the ends of the path).
-/

@[expose] public section

namespace PrimeOrderSubgroups

universe u

variable {G : Type u} [Group G]

/-! ### The quotient length -/

section quot

variable (ℓ : Len G) (N : Subgroup G) [N.Normal]

omit [N.Normal] in
private theorem quot_exists (q : G ⧸ N) : ∃ n, ∃ g : G, (g : G ⧸ N) = q ∧ ℓ.l g = n := by
  obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective q
  exact ⟨_, g, hg, rfl⟩

open Classical in
/-- The minimal length of a representative. -/
private noncomputable def quotL (q : G ⧸ N) : ℕ := Nat.find (quot_exists ℓ N q)

omit [N.Normal] in
open Classical in
private theorem quotL_spec (q : G ⧸ N) : ∃ g : G, (g : G ⧸ N) = q ∧ ℓ.l g = quotL ℓ N q :=
  Nat.find_spec (quot_exists ℓ N q)

omit [N.Normal] in
open Classical in
private theorem quotL_le (g : G) : quotL ℓ N (g : G ⧸ N) ≤ ℓ.l g :=
  Nat.find_min' (quot_exists ℓ N _) ⟨g, rfl, rfl⟩

/-- The length function of a quotient: the least length of a representative. -/
@[no_expose] noncomputable def Len.quot : Len (G ⧸ N) where
  l := quotL ℓ N
  one := by
    have := quotL_le ℓ N 1
    rw [ℓ.one] at this
    exact Nat.le_zero.1 this
  eq_one := by
    intro q hq
    obtain ⟨g, rfl, hg⟩ := quotL_spec ℓ N q
    rw [hq] at hg
    rw [ℓ.eq_one g hg]
    rfl
  inv := by
    have key : ∀ q : G ⧸ N, quotL ℓ N q⁻¹ ≤ quotL ℓ N q := by
      intro q
      obtain ⟨g, rfl, hg⟩ := quotL_spec ℓ N q
      rw [← hg, ← ℓ.inv]
      exact quotL_le ℓ N g⁻¹
    intro q
    refine le_antisymm (key q) ?_
    have := key q⁻¹
    rwa [inv_inv] at this
  mul := by
    intro q q'
    obtain ⟨g, rfl, hg⟩ := quotL_spec ℓ N q
    obtain ⟨g', rfl, hg'⟩ := quotL_spec ℓ N q'
    rw [← hg, ← hg']
    exact (quotL_le ℓ N (g * g')).trans (ℓ.mul g g')
  geod := by
    intro q k hk
    obtain ⟨g, rfl, hg⟩ := quotL_spec ℓ N q
    rw [← hg] at hk
    obtain ⟨m, hm1, hm2⟩ := ℓ.geod g k hk
    have h1 := quotL_le ℓ N m
    have h2 := quotL_le ℓ N (m⁻¹ * g)
    have h3 : quotL ℓ N (g : G ⧸ N) ≤
        quotL ℓ N (m : G ⧸ N) + quotL ℓ N ((m⁻¹ * g : G) : G ⧸ N) := by
      obtain ⟨a, ha, ha'⟩ := quotL_spec ℓ N (m : G ⧸ N)
      obtain ⟨b, hb, hb'⟩ := quotL_spec ℓ N ((m⁻¹ * g : G) : G ⧸ N)
      rw [← ha', ← hb']
      have e : (g : G ⧸ N) = ((a * b : G) : G ⧸ N) := by
        rw [QuotientGroup.mk_mul, ha, hb, ← QuotientGroup.mk_mul]
        simp
      rw [e]
      exact (quotL_le ℓ N (a * b)).trans (ℓ.mul a b)
    have e2 : ((m : G ⧸ N))⁻¹ * (g : G ⧸ N) = ((m⁻¹ * g : G) : G ⧸ N) := rfl
    refine ⟨m, by omega, ?_⟩
    rw [e2]
    omega
  fin := by
    intro n
    refine ((ℓ.fin n).image (fun g : G => (g : G ⧸ N))).subset ?_
    intro q hq
    obtain ⟨g, rfl, hg⟩ := quotL_spec ℓ N q
    exact ⟨g, by rw [Set.mem_ofPred_eq, hg]; exact hq, rfl⟩

/-- The quotient map does not increase distances. -/
theorem quot_D_le (u v : G) : (ℓ.quot N).D (u : G ⧸ N) (v : G ⧸ N) ≤ ℓ.D u v := by
  have e : ((u : G ⧸ N))⁻¹ * (v : G ⧸ N) = ((u⁻¹ * v : G) : G ⧸ N) := rfl
  change quotL ℓ N _ ≤ _
  rw [e]
  exact quotL_le ℓ N _

/-- Each point of the quotient has a lift whose distance to `u` is the distance in the quotient. -/
theorem exists_lift (u : G) (y : G ⧸ N) :
    ∃ v : G, (v : G ⧸ N) = y ∧ ℓ.D u v = (ℓ.quot N).D (u : G ⧸ N) y := by
  obtain ⟨g, hg, hg'⟩ := quotL_spec ℓ N ((u : G ⧸ N)⁻¹ * y)
  refine ⟨u * g, ?_, ?_⟩
  · rw [QuotientGroup.mk_mul, hg]
    simp
  · unfold Len.D
    rw [inv_mul_cancel_left, hg']
    rfl

/-- Left multiplication by an element of `N` does not change the image in `G ⧸ N`: the
normal-subgroup left-factor corollary of `QuotientGroup.eq_one_iff` via `QuotientGroup.mk_mul`. -/
theorem mk_mul_of_mem {n : G} (hn : n ∈ N) (u : G) : ((n * u : G) : G ⧸ N) = (u : G ⧸ N) := by
  rw [QuotientGroup.mk_mul, (QuotientGroup.eq_one_iff n).2 hn, one_mul]

end quot

/-! ### Small cancellation data with a line structure -/

/-- Small cancellation conditions where `B` is like a line on which `R₀` translates by about `L`. -/
structure SCR (ℓ : Len G) (E R₀ : Subgroup G) (B : Set G) (C L : ℕ) : Prop
    extends SC ℓ E R₀ B C L where
  /-- An element of `R₀` brings two points of `B` to distance at most about `L / 2`. -/
  half₀ : ∀ x ∈ B, ∀ y ∈ B, ∃ ρ ∈ R₀, 2 * ℓ.D x (ρ * y) ≤ L + C
  /-- An element of `R₀` almost identifies two points of `B` at distance about `L`. -/
  round₀ : ∀ x ∈ B, ∀ y ∈ B, ∀ T, ℓ.D x y ≤ L + T → L ≤ ℓ.D x y + T →
    ∃ ρ ∈ R₀, ℓ.D (ρ * x) y ≤ 2 * T + C
  /-- From `y` to `x` along `B`, the distance to `v` takes each value up to an error of `C`. -/
  chain₀ : ∀ x ∈ B, ∀ y ∈ B, ∀ v k, ℓ.D y v ≤ k → k < ℓ.D x v →
    ∃ P ∈ B, ℓ.D x P + ℓ.D P y ≤ ℓ.D x y + C ∧ k < ℓ.D P v ∧ ℓ.D P v ≤ k + C
  /-- The length `L` is large compared with `C`. -/
  big : 20000 * (C + 1) ≤ L

namespace SCR

open SC

variable {ℓ : Len G} {E R₀ : Subgroup G} {B : Set G} {C L : ℕ}

/-- Some rotation about a translate brings two of its points within about `L / 2` of each other. -/
theorem half (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {x y : G} (hx : x ∈ A E B a) (hy : y ∈ A E B a) :
    ∃ ρ ∈ rot E R₀ (Sum.inl a), 2 * ℓ.D x (ρ * y) ≤ L + C := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.toSC.mem_A] at hx hy
    obtain ⟨ρ, hρ, H⟩ := h.half₀ _ hx _ hy
    refine ⟨g * ρ * g⁻¹, (h.toSC.mem_rot_mk).2 (by simpa [mul_assoc] using hρ), ?_⟩
    rw [← ℓ.D_mul g] at H
    simpa [mul_assoc] using H

private theorem round (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {x y : G} (hx : x ∈ A E B a)
    (hy : y ∈ A E B a) {T : ℕ} (h1 : ℓ.D x y ≤ L + T) (h2 : L ≤ ℓ.D x y + T) :
    ∃ ρ ∈ rot E R₀ (Sum.inl a), ℓ.D (ρ * x) y ≤ 2 * T + C := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.toSC.mem_A] at hx hy
    obtain ⟨ρ, hρ, H⟩ := h.round₀ _ hx _ hy T (by simpa using h1) (by simpa using h2)
    refine ⟨g * ρ * g⁻¹, (h.toSC.mem_rot_mk).2 (by simpa [mul_assoc] using hρ), ?_⟩
    rw [← ℓ.D_mul g] at H
    simpa [mul_assoc] using H

private theorem chain (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {x y : G} (hx : x ∈ A E B a)
    (hy : y ∈ A E B a) {v : G} {k : ℕ} (h1 : ℓ.D y v ≤ k) (h2 : k < ℓ.D x v) :
    ∃ P ∈ A E B a, ℓ.D x P + ℓ.D P y ≤ ℓ.D x y + C ∧ k < ℓ.D P v ∧ ℓ.D P v ≤ k + C := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.toSC.mem_A] at hx hy
    have e : ∀ u, ℓ.D (g⁻¹ * u) (g⁻¹ * v) = ℓ.D u v := fun u => ℓ.D_mul _ _ _
    obtain ⟨P, hP, H1, H2, H3⟩ := h.chain₀ _ hx _ hy (g⁻¹ * v) k (by rwa [e]) (by rwa [e])
    have e2 : ∀ u, ℓ.D u (g * P) = ℓ.D (g⁻¹ * u) P := fun u => by
      rw [← ℓ.D_mul g⁻¹ u]
      simp
    refine ⟨g * P, (h.toSC.mem_A).2 (by simpa using hP), ?_, ?_, ?_⟩
    · rw [e2, ℓ.D_comm (g * P), e2, ℓ.D_comm (g⁻¹ * y) P]
      simpa using H1
    · rw [ℓ.D_comm (g * P), e2, ℓ.D_comm _ P]
      exact H2
    · rw [ℓ.D_comm (g * P), e2, ℓ.D_comm _ P]
      exact H3

/-- The kernel of the quotient: the normal closure of `R₀`. -/
abbrev N (R₀ : Subgroup G) : Subgroup G := Subgroup.normalClosure (R₀ : Set G)

/-- The rotations about a coset lie in the normal closure of `R₀`. -/
theorem rot_le_N (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {ρ : G} (hρ : ρ ∈ rot E R₀ (Sum.inl a)) :
    ρ ∈ N R₀ := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.toSC.mem_rot_mk] at hρ
    have h1 : g⁻¹ * ρ * g ∈ N R₀ := Subgroup.subset_normalClosure hρ
    have := (Subgroup.normalClosure_normal (s := (R₀ : Set G))).conj_mem _ h1 g
    simpa [mul_assoc] using this

private theorem rot_A (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {ρ x : G} (hρ : ρ ∈ rot E R₀ (Sum.inl a))
    (hx : x ∈ A E B a) : ρ * x ∈ A E B a := by
  induction a using QuotientGroup.induction_on with
  | H g =>
    rw [h.toSC.mem_rot_mk] at hρ
    rw [h.toSC.mem_A] at hx ⊢
    have := h.inv _ (h.le hρ) _ hx
    simpa [mul_assoc] using this

set_option quotPrecheck false in
local notation "D'" => Len.D (Len.quot ℓ (N R₀))

private theorem apex_close (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {x y : G} (hx : x ∈ A E B a)
    (hy : y ∈ A E B a) : 2 * D' (x : G ⧸ N R₀) (y : G ⧸ N R₀) ≤ L + C := by
  obtain ⟨ρ, hρ, H⟩ := h.half hx hy
  have h1 := quot_D_le ℓ (N R₀) x (ρ * y)
  rw [mk_mul_of_mem _ (h.rot_le_N hρ)] at h1
  omega

/-- If `s`, `s'` are no closer in the quotient, their projections are `(L + 3 * C) / 2`-close. -/
theorem red_proj (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {s s' p q : G}
    (hs : ℓ.D s s' ≤ D' (s : G ⧸ N R₀) (s' : G ⧸ N R₀)) (hp : ℓ.Near (A E B a) s p)
    (hq : ℓ.Near (A E B a) s' q) : 2 * ℓ.D p q ≤ L + 3 * C := by
  obtain ⟨ρ, hρ, H⟩ := h.half hp.1 hq.1
  have h1 := quot_D_le ℓ (N R₀) s (ρ * s')
  rw [mk_mul_of_mem _ (h.rot_le_N hρ)] at h1
  have h2 := h.toSC.pr_A a s s' p q hp hq
  have t1 := ℓ.D_tri s p (ρ * s')
  have t2 := ℓ.D_tri p (ρ * q) (ρ * s')
  have e := ℓ.D_mul ρ q s'
  have := h.big
  omega

/-! ### Quadrilaterals with cut corners -/

/-- A cut corner: either an uncut corner or a short arc along some translate of `B`. -/
private def Cor (ℓ : Len G) (E : Subgroup G) (B : Set G) (C : ℕ) (u v : G) : Prop :=
  u = v ∨ ∃ a : G ⧸ E, ∃ P ∈ A E B a, ∃ Q ∈ A E B a,
    ℓ.D u P ≤ 3 * C ∧ ℓ.D v Q ≤ 3 * C ∧ ℓ.D u v ≤ 900 * C

private theorem Cor.mul (h : SCR ℓ E R₀ B C L) {u v : G} (H : Cor ℓ E B C u v) (g : G) :
    Cor ℓ E B C (g * u) (g * v) := by
  rcases H with rfl | ⟨a, P, hP, Q, hQ, h1, h2, h3⟩
  · exact Or.inl rfl
  · exact Or.inr ⟨g • a, g * P, (h.toSC.smul_A g a).2 hP, g * Q, (h.toSC.smul_A g a).2 hQ,
      by simpa using h1, by simpa using h2, by simpa using h3⟩

private theorem Cor.dist {u v : G} (H : Cor ℓ E B C u v) : ℓ.D u v ≤ 900 * C := by
  rcases H with rfl | ⟨a, P, hP, Q, hQ, h1, h2, h3⟩
  · simp
  · exact h3

/-- Nearest points of `u` and `v` in a translate are at distance at most `D u v + C`. -/
theorem lip (h : SCR ℓ E R₀ B C L) {a : G ⧸ E} {u v p q : G} (hp : ℓ.Near (A E B a) u p)
    (hq : ℓ.Near (A E B a) v q) : ℓ.D p q ≤ ℓ.D u v + C := by
  have := h.toSC.pr_A a u v p q hp hq
  omega

private theorem Cor.proj (h : SCR ℓ E R₀ B C L) {u v : G} (H : Cor ℓ E B C u v) {a : G ⧸ E}
    {p q : G} (hp : ℓ.Near (A E B a) u p) (hq : ℓ.Near (A E B a) v q) (hpq : 9 * C < ℓ.D p q) :
    (∃ P ∈ A E B a, ℓ.D u P ≤ 3 * C) ∧ ∃ Q ∈ A E B a, ℓ.D v Q ≤ 3 * C := by
  rcases H with rfl | ⟨b, P, hP, Q, hQ, h1, h2, h3⟩
  · have := h.lip hp hq
    have := ℓ.D_self u
    omega
  · by_cases hab : a = b
    · subst hab
      exact ⟨⟨P, hP, h1⟩, Q, hQ, h2⟩
    · exfalso
      obtain ⟨P₀, hP₀⟩ := ℓ.exists_near (h.toSC.ne_A a) P
      obtain ⟨Q₀, hQ₀⟩ := ℓ.exists_near (h.toSC.ne_A a) Q
      have e1 := h.toSC.small_A hab hP hQ hP₀ hQ₀
      have e2 := h.lip hp hP₀
      have e3 := h.lip hq hQ₀
      have t1 := ℓ.D_tri p P₀ q
      have t2 := ℓ.D_tri P₀ Q₀ q
      have c1 := ℓ.D_comm q Q₀
      omega

variable (ℓ E R₀ B C) in
/-- A closed quadrilateral of the quotient, with cut corners and lifted sides. -/
private structure Quad (x y z w : G ⧸ N R₀) where
  (s0 s1 s2 s3 s4 s5 s6 s7 n : G)
  hn : n ∈ N R₀
  e1 : D' x (s0 : G ⧸ N R₀) + ℓ.D s0 s1 + D' (s1 : G ⧸ N R₀) y = D' x y
  e2 : D' y (s2 : G ⧸ N R₀) + ℓ.D s2 s3 + D' (s3 : G ⧸ N R₀) z = D' y z
  e3 : D' z (s4 : G ⧸ N R₀) + ℓ.D s4 s5 + D' (s5 : G ⧸ N R₀) w = D' z w
  e4 : D' w (s6 : G ⧸ N R₀) + ℓ.D s6 s7 + D' (s7 : G ⧸ N R₀) x = D' w x
  c1 : Cor ℓ E B C s1 s2
  c2 : Cor ℓ E B C s3 s4
  c3 : Cor ℓ E B C s5 s6
  c4 : Cor ℓ E B C s7 (n * s0)

namespace Quad

variable {x y z w : G ⧸ N R₀}

/-- The total length of the sides. -/
private def size (q : Quad ℓ E R₀ B C x y z w) : ℕ :=
  ℓ.D q.s0 q.s1 + ℓ.D q.s2 q.s3 + ℓ.D q.s4 q.s5 + ℓ.D q.s6 q.s7

/-- Cyclic rotation of the sides. -/
private def rotate (h : SCR ℓ E R₀ B C L) (q : Quad ℓ E R₀ B C x y z w) :
    Quad ℓ E R₀ B C y z w x where
  s0 := q.s2
  s1 := q.s3
  s2 := q.s4
  s3 := q.s5
  s4 := q.s6
  s5 := q.s7
  s6 := q.n * q.s0
  s7 := q.n * q.s1
  n := q.n
  hn := q.hn
  e1 := q.e2
  e2 := q.e3
  e3 := q.e4
  e4 := by
    rw [mk_mul_of_mem _ q.hn, mk_mul_of_mem _ q.hn, ℓ.D_mul]
    exact q.e1
  c1 := q.c2
  c2 := q.c3
  c3 := q.c4
  c4 := q.c1.mul h q.n

private theorem size_rotate (h : SCR ℓ E R₀ B C L) (q : Quad ℓ E R₀ B C x y z w) :
    (q.rotate h).size = q.size := by
  simp only [size, rotate, ℓ.D_mul]
  omega

end Quad

/-- A point close to a geodesic is close to a point on it. -/
private theorem side_pt {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) {s s' P : G}
    (hP : ℓ.D s P + ℓ.D P s' ≤ ℓ.D s s' + 2 * C) :
    ∃ m, ℓ.D s m + ℓ.D m s' = ℓ.D s s' ∧ ℓ.D m P ≤ 3 * C := by
  by_cases h1 : ℓ.D s P ≤ ℓ.D s s'
  · obtain ⟨m, hm1, hm2⟩ := ℓ.exists_between s s' _ h1
    refine ⟨m, by omega, ?_⟩
    have := H s m s' P
    have c1 := ℓ.D_comm s' P
    omega
  · refine ⟨s', by simp, ?_⟩
    rw [ℓ.D_comm]
    omega

private theorem red_of_eq {x y : G ⧸ N R₀} {s s' : G}
    (e : D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y) :
    ℓ.D s s' ≤ D' (s : G ⧸ N R₀) (s' : G ⧸ N R₀) := by
  have t1 := (Len.quot ℓ (N R₀)).D_tri x (s : G ⧸ N R₀) y
  have t2 := (Len.quot ℓ (N R₀)).D_tri (s : G ⧸ N R₀) (s' : G ⧸ N R₀) y
  omega

/-- Shortening a side at its end. -/
private theorem side_left {x y : G ⧸ N R₀} {s s' m : G}
    (e : D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y)
    (hm : ℓ.D s m + ℓ.D m s' = ℓ.D s s') :
    D' x (s : G ⧸ N R₀) + ℓ.D s m + D' (m : G ⧸ N R₀) y = D' x y := by
  have t1 := (Len.quot ℓ (N R₀)).D_tri x (s : G ⧸ N R₀) y
  have t2 := (Len.quot ℓ (N R₀)).D_tri (s : G ⧸ N R₀) (m : G ⧸ N R₀) y
  have t3 := (Len.quot ℓ (N R₀)).D_tri (m : G ⧸ N R₀) (s' : G ⧸ N R₀) y
  have q1 := quot_D_le ℓ (N R₀) s m
  have q2 := quot_D_le ℓ (N R₀) m s'
  omega

/-- Shortening a side at its start. -/
private theorem side_right {x y : G ⧸ N R₀} {s s' m : G}
    (e : D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y)
    (hm : ℓ.D s m + ℓ.D m s' = ℓ.D s s') :
    D' x (m : G ⧸ N R₀) + ℓ.D m s' + D' (s' : G ⧸ N R₀) y = D' x y := by
  have t1 := (Len.quot ℓ (N R₀)).D_tri x (m : G ⧸ N R₀) y
  have t2 := (Len.quot ℓ (N R₀)).D_tri (m : G ⧸ N R₀) (s' : G ⧸ N R₀) y
  have t3 := (Len.quot ℓ (N R₀)).D_tri x (s : G ⧸ N R₀) (m : G ⧸ N R₀)
  have q1 := quot_D_le ℓ (N R₀) s m
  have q2 := quot_D_le ℓ (N R₀) m s'
  omega

/-- Cutting a corner more deeply. -/
private theorem cut12 {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (h : SCR ℓ E R₀ B C L)
    {x y z w : G ⧸ N R₀} (q : Quad ℓ E R₀ B C x y z w) {a : G ⧸ E} {p0 p3 : G}
    (h0 : ℓ.Near (A E B a) q.s0 p0) (h3 : ℓ.Near (A E B a) q.s3 p3)
    (h03 : L ≤ ℓ.D p0 p3 + 430 * C) : ∃ q' : Quad ℓ E R₀ B C x y z w, q'.size < q.size := by
  have hbig := h.big
  obtain ⟨p1, h1⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s1
  obtain ⟨p2, h2⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s2
  have r1 := h.red_proj (red_of_eq q.e1) h0 h1
  have r2 := h.red_proj (red_of_eq q.e2) h2 h3
  have k1 := q.c1.dist
  have k2 := h.lip h1 h2
  have t1 := ℓ.D_tri p0 p1 p3
  have t2 := ℓ.D_tri p1 p2 p3
  have g1 := h.toSC.pr_A a _ _ _ _ h0 h1
  have g2 := h.toSC.pr_A a _ _ _ _ h2 h3
  obtain ⟨P, hP, hP1, hP2, hP3⟩ : ∃ P ∈ A E B a, ℓ.D p0 P + ℓ.D P p1 ≤ ℓ.D p0 p1 + C ∧
      L ≤ ℓ.D P p3 + 430 * C ∧ ℓ.D P p3 ≤ L + 430 * C := by
    by_cases hc : ℓ.D p0 p3 ≤ L
    · exact ⟨p0, h0.1, by simp, h03, by omega⟩
    · obtain ⟨P, hP, a1, a2, a3⟩ := h.chain h0.1 h1.1 (v := p3) (k := L) (by omega) (by omega)
      exact ⟨P, hP, a1, by omega, by omega⟩
  obtain ⟨ρ, hρ, hρ'⟩ := h.round hP h3.1 hP3 hP2
  have u1 := ℓ.D_tri q.s0 p0 P
  have u2 := ℓ.D_tri P p1 q.s1
  have u3 := ℓ.D_tri q.s2 p2 p3
  have v1 := ℓ.D_comm q.s0 p0
  have v2 := ℓ.D_comm p1 q.s1
  have v3 := ℓ.D_comm p3 q.s3
  obtain ⟨m1, hm1, hm1'⟩ := side_pt H hδ (s := q.s0) (s' := q.s1) (P := P) (by omega)
  obtain ⟨m2, hm2, hm2'⟩ := side_pt H hδ (s := q.s2) (s' := q.s3) (P := p3) (by omega)
  have w1 := ℓ.D_tri (ρ * m1) (ρ * P) m2
  have w2 := ℓ.D_tri (ρ * P) p3 m2
  have w3 := ℓ.D_mul ρ m1 P
  have w4 := ℓ.D_comm p3 m2
  have hρN := h.rot_le_N hρ
  have x1 := ℓ.D_tri P m1 p3
  have x2 := ℓ.D_tri m1 q.s1 p3
  have x3 := ℓ.D_tri q.s1 q.s2 p3
  have x4 := ℓ.D_tri q.s2 m2 p3
  have x5 := ℓ.D_comm P m1
  refine ⟨{ s0 := ρ * q.s0, s1 := ρ * m1, s2 := m2, s3 := q.s3, s4 := q.s4, s5 := q.s5,
            s6 := q.s6, s7 := q.s7, n := q.n * ρ⁻¹,
            hn := mul_mem q.hn (inv_mem hρN), e1 := ?_, e2 := side_right q.e2 hm2, e3 := q.e3,
            e4 := q.e4, c1 := ?_, c2 := q.c2, c3 := q.c3, c4 := by simpa using q.c4 }, ?_⟩
  · rw [mk_mul_of_mem _ hρN, mk_mul_of_mem _ hρN, ℓ.D_mul]
    exact side_left q.e1 hm1
  · refine Or.inr ⟨a, ρ * P, h.rot_A hρ hP, p3, h3.1, by omega, hm2', by omega⟩
  · simp only [Quad.size, ℓ.D_mul]
    omega

/-- Cutting the closing corner. -/
private theorem cut41 {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (h : SCR ℓ E R₀ B C L)
    {x y z w : G ⧸ N R₀} (q : Quad ℓ E R₀ B C x y z w) {a : G ⧸ E} {p0 p1 p6 p8 : G}
    (h0 : ℓ.Near (A E B a) q.s0 p0) (h1 : ℓ.Near (A E B a) q.s1 p1)
    (h6 : ℓ.Near (A E B a) q.s6 p6) (h8 : ℓ.Near (A E B a) (q.n * q.s0) p8)
    (h08 : L ≤ ℓ.D p0 p8 + 400 * C) (h16 : ℓ.D p1 p6 ≤ 30 * C) :
    ∃ q' : Quad ℓ E R₀ B C x y z w, q'.size < q.size := by
  have hbig := h.big
  obtain ⟨p7, h7⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s7
  have r1 := h.red_proj (red_of_eq q.e1) h0 h1
  have r2 := h.red_proj (red_of_eq q.e4) h6 h7
  have k1 := q.c4.dist
  have k2 := h.lip h7 h8
  have t1 := ℓ.D_tri p0 p1 p8
  have t2 := ℓ.D_tri p1 p6 p8
  have t3 := ℓ.D_tri p6 p7 p8
  have g1 := h.toSC.pr_A a _ _ _ _ h0 h1
  have g2 := h.toSC.pr_A a _ _ _ _ h6 h7
  have u1 := ℓ.D_tri q.s0 p0 p1
  have u2 := ℓ.D_tri p6 p7 q.s7
  obtain ⟨m1, hm1, hm1'⟩ := side_pt H hδ (s := q.s0) (s' := q.s1) (P := p1) (by omega)
  obtain ⟨m2, hm2, hm2'⟩ := side_pt H hδ (s := q.s6) (s' := q.s7) (P := p6) (by omega)
  have w1 := ℓ.D_tri m2 p6 m1
  have w2 := ℓ.D_tri p6 p1 m1
  have w3 := ℓ.D_comm p6 p1
  have w4 := ℓ.D_comm p1 m1
  have w5 := ℓ.D_tri q.s0 m1 p1
  have w6 := h0.2 p1 h1.1
  have w7 := ℓ.D_tri p0 q.s0 p1
  have w8 := ℓ.D_comm p0 q.s0
  refine ⟨{ s0 := m1, s1 := q.s1, s2 := q.s2, s3 := q.s3, s4 := q.s4, s5 := q.s5,
            s6 := q.s6, s7 := m2, n := 1, hn := one_mem _, e1 := side_right q.e1 hm1,
            e2 := q.e2, e3 := q.e3, e4 := side_left q.e4 hm2, c1 := q.c1, c2 := q.c2,
            c3 := q.c3, c4 := ?_ }, ?_⟩
  · rw [one_mul]
    exact Or.inr ⟨a, p6, h6.1, p1, h1.1, hm2', hm1', by omega⟩
  · simp only [Quad.size]
    omega

variable (ℓ R₀) in
/-- The four-point inequality of the quotient. -/
private def FP (M : ℕ) (x y z w : G ⧸ N R₀) : Prop :=
  D' x z + D' y w ≤ D' x y + D' z w + M ∨ D' x z + D' y w ≤ D' x w + D' y z + M

private theorem FP.rot {M : ℕ} {x y z w : G ⧸ N R₀} (H : FP ℓ R₀ M y z w x) :
    FP ℓ R₀ M x y z w := by
  unfold FP at H ⊢
  have c1 := (Len.quot ℓ (N R₀)).D_comm z x
  have c2 := (Len.quot ℓ (N R₀)).D_comm w x
  have c3 := (Len.quot ℓ (N R₀)).D_comm y x
  omega

/-- Opposite sides near a common translate. -/
private theorem opp (h : SCR ℓ E R₀ B C L) {x y z w : G ⧸ N R₀} {a : G ⧸ E} {b b' : G}
    (hb : b ∈ A E B a) (hb' : b' ∈ A E B a)
    (h1 : D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + 6 * C)
    (h2 : D' z (b' : G ⧸ N R₀) + D' (b' : G ⧸ N R₀) w ≤ D' z w + 6 * C) :
    FP ℓ R₀ (L + 6000 * C) x y z w := by
  left
  have k := h.apex_close hb hb'
  have t1 := (Len.quot ℓ (N R₀)).D_tri x (b : G ⧸ N R₀) z
  have t2 := (Len.quot ℓ (N R₀)).D_tri (b : G ⧸ N R₀) (b' : G ⧸ N R₀) z
  have t3 := (Len.quot ℓ (N R₀)).D_tri y (b : G ⧸ N R₀) w
  have t4 := (Len.quot ℓ (N R₀)).D_tri (b : G ⧸ N R₀) (b' : G ⧸ N R₀) w
  have c1 := (Len.quot ℓ (N R₀)).D_comm (b' : G ⧸ N R₀) z
  have c2 := (Len.quot ℓ (N R₀)).D_comm (b : G ⧸ N R₀) y
  omega

private theorem near_side {x y : G ⧸ N R₀} {s s' b : G} {k : ℕ}
    (e : D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y)
    (hb : ℓ.D s b + ℓ.D b s' ≤ ℓ.D s s' + k) :
    D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + k := by
  have t1 := (Len.quot ℓ (N R₀)).D_tri x (s : G ⧸ N R₀) (b : G ⧸ N R₀)
  have t2 := (Len.quot ℓ (N R₀)).D_tri (b : G ⧸ N R₀) (s' : G ⧸ N R₀) y
  have q1 := quot_D_le ℓ (N R₀) s b
  have q2 := quot_D_le ℓ (N R₀) b s'
  omega

private theorem quad_fp {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (hC : 1 ≤ C) (h : SCR ℓ E R₀ B C L) :
    ∀ m : ℕ, ∀ x y z w : G ⧸ N R₀, ∀ q : Quad ℓ E R₀ B C x y z w, q.size = m →
      FP ℓ R₀ (L + 6000 * C) x y z w := by
  have hbig := h.big
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro x y z w q hq
    have next : ∀ {x y z w : G ⧸ N R₀} (q₁ : Quad ℓ E R₀ B C x y z w), q₁.size = q.size →
        (∃ q' : Quad ℓ E R₀ B C x y z w, q'.size < q₁.size) → FP ℓ R₀ (L + 6000 * C) x y z w := by
      rintro x y z w q₁ h1 ⟨q', h2⟩
      exact ih q'.size (by omega) _ _ _ _ q' rfl
    by_cases hn : q.n = 1
    · -- the lifted quadrilateral closes up
      have c4 := q.c4.dist
      rw [hn, one_mul] at c4
      have c1 := q.c1.dist
      have c2 := q.c2.dist
      have c3 := q.c3.dist
      have hh := H q.s0 q.s1 q.s3 q.s5
      have t1 := (Len.quot ℓ (N R₀)).D_tri x (q.s0 : G ⧸ N R₀) z
      have t2 := (Len.quot ℓ (N R₀)).D_tri (q.s0 : G ⧸ N R₀) (q.s3 : G ⧸ N R₀) z
      have t3 := (Len.quot ℓ (N R₀)).D_tri y (q.s1 : G ⧸ N R₀) w
      have t4 := (Len.quot ℓ (N R₀)).D_tri (q.s1 : G ⧸ N R₀) (q.s5 : G ⧸ N R₀) w
      have r1 := quot_D_le ℓ (N R₀) q.s0 q.s3
      have r2 := quot_D_le ℓ (N R₀) q.s1 q.s5
      have e1 := q.e1
      have e2 := q.e2
      have e3 := q.e3
      have e4 := q.e4
      have d1 := (Len.quot ℓ (N R₀)).D_comm (q.s1 : G ⧸ N R₀) y
      have d3 := (Len.quot ℓ (N R₀)).D_comm (q.s0 : G ⧸ N R₀) x
      have d4 := (Len.quot ℓ (N R₀)).D_comm w x
      have d5 := (Len.quot ℓ (N R₀)).D_comm (q.s5 : G ⧸ N R₀) w
      have d6 := (Len.quot ℓ (N R₀)).D_comm (q.s7 : G ⧸ N R₀) x
      have d7 := (Len.quot ℓ (N R₀)).D_comm (q.s3 : G ⧸ N R₀) z
      -- hairs at the corners
      have k1 := (Len.quot ℓ (N R₀)).D_tri z (q.s4 : G ⧸ N R₀) (q.s3 : G ⧸ N R₀)
      have k1' := quot_D_le ℓ (N R₀) q.s4 q.s3
      have k2 := (Len.quot ℓ (N R₀)).D_tri y (q.s2 : G ⧸ N R₀) (q.s1 : G ⧸ N R₀)
      have k2' := quot_D_le ℓ (N R₀) q.s2 q.s1
      have k3 := (Len.quot ℓ (N R₀)).D_tri w (q.s6 : G ⧸ N R₀) (q.s5 : G ⧸ N R₀)
      have k3' := quot_D_le ℓ (N R₀) q.s6 q.s5
      have k4 := (Len.quot ℓ (N R₀)).D_tri x (q.s7 : G ⧸ N R₀) (q.s0 : G ⧸ N R₀)
      have k4' := quot_D_le ℓ (N R₀) q.s7 q.s0
      have f1 := ℓ.D_comm q.s4 q.s3
      have f2 := ℓ.D_comm q.s2 q.s1
      have f3 := ℓ.D_comm q.s6 q.s5
      have g1 := ℓ.D_tri q.s3 q.s4 q.s5
      have g2 := ℓ.D_tri q.s1 q.s2 q.s3
      have g3 := ℓ.D_tri q.s5 q.s6 q.s0
      have g4 := ℓ.D_tri q.s6 q.s7 q.s0
      have g5 := ℓ.D_comm q.s0 q.s5
      unfold FP
      omega
    obtain ⟨a, p0, p8, h0, h8, h08⟩ := h.toSC.gl (by omega) q.hn hn q.s0
    obtain ⟨p1, h1⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s1
    obtain ⟨p2, h2⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s2
    obtain ⟨p3, h3⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s3
    obtain ⟨p4, h4⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s4
    obtain ⟨p5, h5⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s5
    obtain ⟨p6, h6⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s6
    obtain ⟨p7, h7⟩ := ℓ.exists_near (h.toSC.ne_A a) q.s7
    -- a side which touches the translate
    have touch : ∀ {x y : G ⧸ N R₀} {s s' p p' : G},
        D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y →
        ℓ.Near (A E B a) s p → ℓ.Near (A E B a) s' p' → C < ℓ.D p p' →
        ∃ b ∈ A E B a, D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + 6 * C := by
      intro x y s s' p p' e hp hp' hpp
      refine ⟨p, hp.1, near_side e ?_⟩
      have := h.toSC.pr_A a _ _ _ _ hp hp'
      have := ℓ.D_tri p p' s'
      omega
    have endR : ∀ {x y : G ⧸ N R₀} {s s' P : G},
        D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y → P ∈ A E B a →
        ℓ.D s' P ≤ 3 * C →
        ∃ b ∈ A E B a, D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + 6 * C := by
      intro x y s s' P e hP hs
      refine ⟨P, hP, near_side e ?_⟩
      have := ℓ.D_tri s s' P
      have := ℓ.D_comm P s'
      omega
    have endL : ∀ {x y : G ⧸ N R₀} {s s' P : G},
        D' x (s : G ⧸ N R₀) + ℓ.D s s' + D' (s' : G ⧸ N R₀) y = D' x y → P ∈ A E B a →
        ℓ.D s P ≤ 3 * C →
        ∃ b ∈ A E B a, D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + 6 * C := by
      intro x y s s' P e hP hs
      refine ⟨P, hP, near_side e ?_⟩
      have := ℓ.D_tri P s s'
      have := ℓ.D_comm P s
      omega
    have e1' : D' x ((q.n * q.s0 : G) : G ⧸ N R₀) + ℓ.D (q.n * q.s0) (q.n * q.s1) +
        D' ((q.n * q.s1 : G) : G ⧸ N R₀) y = D' x y := by
      rw [mk_mul_of_mem _ q.hn, mk_mul_of_mem _ q.hn, ℓ.D_mul]
      exact q.e1
    let S (x y : G ⧸ N R₀) : Prop :=
      ∃ b ∈ A E B a, D' x (b : G ⧸ N R₀) + D' (b : G ⧸ N R₀) y ≤ D' x y + 6 * C
    have a1 : ¬ S x y → ℓ.D p0 p1 ≤ C ∧ ℓ.D p1 p2 ≤ 9 * C ∧ ℓ.D p7 p8 ≤ 9 * C := by
      intro hS
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_le] at hc <;> apply hS
      · exact touch q.e1 h0 h1 hc
      · obtain ⟨⟨P, hP, hP'⟩, -⟩ := q.c1.proj h h1 h2 hc
        exact endR q.e1 hP hP'
      · obtain ⟨-, P, hP, hP'⟩ := q.c4.proj h h7 h8 hc
        exact endL e1' hP hP'
    have a2 : ¬ S y z → ℓ.D p2 p3 ≤ C ∧ ℓ.D p1 p2 ≤ 9 * C ∧ ℓ.D p3 p4 ≤ 9 * C := by
      intro hS
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_le] at hc <;> apply hS
      · exact touch q.e2 h2 h3 hc
      · obtain ⟨-, P, hP, hP'⟩ := q.c1.proj h h1 h2 hc
        exact endL q.e2 hP hP'
      · obtain ⟨⟨P, hP, hP'⟩, -⟩ := q.c2.proj h h3 h4 hc
        exact endR q.e2 hP hP'
    have a3 : ¬ S z w → ℓ.D p4 p5 ≤ C ∧ ℓ.D p3 p4 ≤ 9 * C ∧ ℓ.D p5 p6 ≤ 9 * C := by
      intro hS
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_le] at hc <;> apply hS
      · exact touch q.e3 h4 h5 hc
      · obtain ⟨-, P, hP, hP'⟩ := q.c2.proj h h3 h4 hc
        exact endL q.e3 hP hP'
      · obtain ⟨⟨P, hP, hP'⟩, -⟩ := q.c3.proj h h5 h6 hc
        exact endR q.e3 hP hP'
    have a4 : ¬ S w x → ℓ.D p6 p7 ≤ C ∧ ℓ.D p5 p6 ≤ 9 * C ∧ ℓ.D p7 p8 ≤ 9 * C := by
      intro hS
      refine ⟨?_, ?_, ?_⟩ <;> by_contra hc <;> rw [not_le] at hc <;> apply hS
      · exact touch q.e4 h6 h7 hc
      · obtain ⟨-, P, hP, hP'⟩ := q.c3.proj h h5 h6 hc
        exact endL q.e4 hP hP'
      · obtain ⟨⟨P, hP, hP'⟩, -⟩ := q.c4.proj h h7 h8 hc
        exact endR q.e4 hP hP'
    have t1 := ℓ.D_tri p0 p1 p8
    have t2 := ℓ.D_tri p1 p2 p8
    have t3 := ℓ.D_tri p2 p3 p8
    have t4 := ℓ.D_tri p3 p4 p8
    have t5 := ℓ.D_tri p4 p5 p8
    have t6 := ℓ.D_tri p5 p6 p8
    have t7 := ℓ.D_tri p6 p7 p8
    by_cases S1 : S x y
    · by_cases S3 : S z w
      · obtain ⟨b, hb, hb1⟩ := S1
        obtain ⟨b', hb', hb1'⟩ := S3
        exact h.opp hb hb' hb1 hb1'
      · by_cases S4 : S w x
        · by_cases S2 : S y z
          · obtain ⟨b, hb, hb1⟩ := S2
            obtain ⟨b', hb', hb1'⟩ := S4
            exact (h.opp hb hb' hb1 hb1').rot
          · -- sides 4 and 1
            have b2 := a2 S2
            have b3 := a3 S3
            refine next q rfl (h.cut41 H hδ q h0 h1 h6 h8 (by omega) ?_)
            have u1 := ℓ.D_tri p1 p2 p6
            have u2 := ℓ.D_tri p2 p3 p6
            have u3 := ℓ.D_tri p3 p4 p6
            have u4 := ℓ.D_tri p4 p5 p6
            omega
        · -- sides 1 and 2
          have b3 := a3 S3
          have b4 := a4 S4
          refine next q rfl (h.cut12 H hδ q h0 h3 ?_)
          have u1 := ℓ.D_tri p0 p3 p8
          omega
    · have b1 := a1 S1
      by_cases S4 : S w x
      · by_cases S2 : S y z
        · obtain ⟨b, hb, hb1⟩ := S2
          obtain ⟨b', hb', hb1'⟩ := S4
          exact (h.opp hb hb' hb1 hb1').rot
        · -- sides 3 and 4
          have b2 := a2 S2
          refine (FP.rot (FP.rot (next ((q.rotate h).rotate h) (by
            rw [Quad.size_rotate, Quad.size_rotate]) (h.cut12 H hδ _ (p0 := p4) (p3 := p7)
              h4 h7 ?_))))
          have u1 := ℓ.D_tri p4 p7 p8
          omega
      · -- sides 2 and 3
        have b4 := a4 S4
        refine FP.rot (next (q.rotate h) (by rw [Quad.size_rotate])
          (h.cut12 H hδ _ (p0 := p2) (p3 := p5) h2 h5 ?_))
        have u1 := ℓ.D_tri p2 p5 p8
        omega

/-- Under small cancellation, the quotient by the normal closure of `R₀` is again hyperbolic. -/
theorem hyp {δ : ℕ} (H : ℓ.Hyp δ) (hδ : δ ≤ C) (hC : 1 ≤ C) (h : SCR ℓ E R₀ B C L) :
    (ℓ.quot (N R₀)).Hyp (L + 6000 * C) := by
  intro x y z w
  obtain ⟨s0, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨s1, rfl, h1⟩ := exists_lift ℓ (N R₀) s0 y
  obtain ⟨s3, rfl, h2⟩ := exists_lift ℓ (N R₀) s1 z
  obtain ⟨s5, rfl, h3⟩ := exists_lift ℓ (N R₀) s3 w
  obtain ⟨s7, h7, h4⟩ := exists_lift ℓ (N R₀) s5 (s0 : G ⧸ N R₀)
  have hn : s7 * s0⁻¹ ∈ N R₀ := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_mul, QuotientGroup.mk_inv, h7]
    simp
  exact h.quad_fp H hδ hC _ _ _ _ _
    { s0 := s0, s1 := s1, s2 := s1, s3 := s3, s4 := s3, s5 := s5, s6 := s5, s7 := s7
      n := s7 * s0⁻¹, hn := hn, e1 := by simp [h1], e2 := by simp [h2], e3 := by simp [h3]
      e4 := by rw [h7]; simp [h4], c1 := Or.inl rfl, c2 := Or.inl rfl, c3 := Or.inl rfl
      c4 := Or.inl (by simp) } rfl

end SCR

end PrimeOrderSubgroups
