/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.SmallCancellation.Internal.HyperbolicGraph

/-!
# From errors proportional to the scale to hyperbolicity

This file proves `PGSpace.four_of_rel4` for a geodesic `ℕ`-valued pseudometric space with an
isometric group action: if for every `R` any four points at pairwise distance at most `R` satisfy
the four-point condition with error `A + R / 1000`, then it holds with constant `2 (8 A + 7) + 1`,
which depends only on `A`.
-/

@[expose] public section

open Subgroup

namespace MathlibExt.GroupTheory.SmallCancellation.Internal

variable {Γ : Type} [Group Γ]

namespace PGSpace
variable (X : PGSpace Γ)

/-- The points `g 0, …, g ℓ` form a geodesic. -/
def Geo (g : ℕ → X.V) (ℓ : ℕ) : Prop := ∀ s t, s ≤ t → t ≤ ℓ → X.d (g s) (g t) = t - s

variable {X}

/-- Any two points are joined by a geodesic, whose last point is at distance `0` from the second
one. -/
theorem exists_geo (a b : X.V) : ∃ g, X.Geo g (X.d a b) ∧ g 0 = a ∧ X.d (g (X.d a b)) b = 0 := by
  have key : ∀ ℓ a, X.d a b = ℓ → ∃ g, X.Geo g ℓ ∧ g 0 = a ∧ X.d (g ℓ) b = 0 := by
    intro ℓ
    induction ℓ with
    | zero =>
      intro a hab
      exact ⟨fun _ => a, fun s t _ _ => by rw [X.d_self]; omega, rfl, hab⟩
    | succ ℓ ih =>
      intro a hab
      obtain ⟨p, h1, h2⟩ := X.d_geod a b 1 (by omega)
      obtain ⟨g, hg, h0, hℓ⟩ := ih p (by omega)
      refine ⟨fun t => if t = 0 then a else g (t - 1), ?_, by simp, by simpa using hℓ⟩
      intro s t hst ht
      rcases Nat.eq_zero_or_pos s with hs | hs
      · subst hs
        rcases Nat.eq_zero_or_pos t with h | h
        · subst h; simp [X.d_self]
        · have e : (if t = 0 then a else g (t - 1)) = g (t - 1) := by simp; omega
          beta_reduce
          rw [e]
          simp only [ite_true]
          have k1 := hg 0 (t - 1) (Nat.zero_le _) (by omega)
          have k2 := hg (t - 1) ℓ (by omega) le_rfl
          rw [h0] at k1
          have t1 := X.d_tri a p (g (t - 1))
          have t2 := X.d_tri a (g (t - 1)) b
          have t3 := X.d_tri (g (t - 1)) (g ℓ) b
          omega
      · have e1 : (if s = 0 then a else g (s - 1)) = g (s - 1) := by simp; omega
        have e2 : (if t = 0 then a else g (t - 1)) = g (t - 1) := by simp; omega
        beta_reduce
        rw [e1, e2, hg (s - 1) (t - 1) (by omega) (by omega)]
        omega
  exact key _ a rfl

private theorem Geo.shift {g : ℕ → X.V} {ℓ : ℕ} (hg : X.Geo g ℓ) (a : ℕ) (ha : a ≤ ℓ) :
    X.Geo (fun t => g (a + t)) (ℓ - a) := by
  intro s t hst ht
  beta_reduce
  rw [hg (a + s) (a + t) (by omega) (by omega)]; omega

private theorem Geo.rev {g : ℕ → X.V} {ℓ : ℕ} (hg : X.Geo g ℓ) : X.Geo (fun t => g (ℓ - t)) ℓ := by
  intro s t hst ht
  beta_reduce
  rw [X.d_comm, hg (ℓ - t) (ℓ - s) (by omega) (by omega)]; omega

private theorem Geo.trunc {g : ℕ → X.V} {ℓ : ℕ} (hg : X.Geo g ℓ) (b : ℕ) (hb : b ≤ ℓ) : X.Geo g b :=
  fun s t hst ht => hg s t hst (by omega)

/-- Triangles of perimeter at most `P` are `m`-slim. -/
private def Slim (X : PGSpace Γ) (P m : ℕ) : Prop :=
  ∀ (g₁ g₂ g₃ : ℕ → X.V) (ℓ₁ ℓ₂ ℓ₃ : ℕ), X.Geo g₁ ℓ₁ → X.Geo g₂ ℓ₂ → X.Geo g₃ ℓ₃ →
    ℓ₁ + ℓ₂ + ℓ₃ ≤ P → X.d (g₁ 0) (g₂ 0) = 0 → X.d (g₂ ℓ₂) (g₃ 0) = 0 → X.d (g₃ ℓ₃) (g₁ ℓ₁) = 0 →
    ∀ j ≤ ℓ₁, (∃ k ≤ ℓ₂, X.d (g₁ j) (g₂ k) ≤ m) ∨ (∃ k ≤ ℓ₃, X.d (g₁ j) (g₃ k) ≤ m)

/-- The four-point condition with error `A + R / 1000`, where `R / 1000` is rounded down, for every
`R` and any four points at distance at most `R` from each other. -/
def Rel4 (X : PGSpace Γ) (A : ℕ) : Prop :=
  ∀ (a b u v : X.V) (R : ℕ), X.d a b ≤ R → X.d u v ≤ R → X.d a u ≤ R → X.d b v ≤ R →
    X.d a v ≤ R → X.d b u ≤ R →
    X.d a b + X.d u v ≤ max (X.d a u + X.d b v) (X.d a v + X.d b u) + (A + R / 1000)

private theorem Rel4.split {A : ℕ} (H : X.Rel4 A) (R : ℕ) {a b c p : X.V} {s : ℕ}
    (hp : X.d a p + X.d p b ≤ X.d a b + s) (h1 : X.d a b ≤ R) (h2 : X.d p c ≤ R)
    (h3 : X.d a p ≤ R) (h4 : X.d p b ≤ R) (h5 : X.d a c ≤ R) (h6 : X.d c b ≤ R) :
    X.d a p + X.d p c ≤ X.d a c + (s + (A + R / 1000)) ∨
      X.d c p + X.d p b ≤ X.d c b + (s + (A + R / 1000)) := by
  have c1 := X.d_comm b c
  have c2 := X.d_comm b p
  have c3 := X.d_comm c p
  have h := H a b p c R h1 h2 h3 (by omega) h5 (by omega)
  simp only [max_def] at h
  split_ifs at h
  · left; omega
  · right; omega

/-- Under `Rel4 A`, let `p` have excess at most `s` over the part of a geodesic `g` from `g a` to
`g b`, where `d(g a, g b)`, `2 d(g a, p)` and `d(p, g b)` are at most `R`. Then `p` is within
`s + A + R / 1000` of a point of this part. -/
private theorem Rel4.near {A : ℕ} (H : X.Rel4 A) (R : ℕ) {g : ℕ → X.V} {ℓ : ℕ} (hg : X.Geo g ℓ)
    {a b : ℕ} (hab : a ≤ b) (hb : b ≤ ℓ) {p : X.V} {s : ℕ}
    (hp : X.d (g a) p + X.d p (g b) ≤ X.d (g a) (g b) + s) (h1 : X.d (g a) (g b) ≤ R)
    (h2 : 2 * X.d (g a) p ≤ R) (h3 : X.d p (g b) ≤ R) :
    ∃ c, a ≤ c ∧ c ≤ b ∧ X.d p (g c) ≤ s + (A + R / 1000) := by
  have hd := hg a b hab hb
  by_cases h : X.d (g a) p ≤ b - a
  · refine ⟨a + X.d (g a) p, by omega, by omega, ?_⟩
    have e1 := hg a (a + X.d (g a) p) (by omega) (by omega)
    have e2 := hg (a + X.d (g a) p) b (by omega) hb
    have c1 := X.d_comm p (g a)
    have c2 := X.d_comm (g (a + X.d (g a) p)) (g a)
    have t := X.d_tri p (g a) (g (a + X.d (g a) p))
    have h := H p (g (a + X.d (g a) p)) (g a) (g b) R (by omega) h1 (by omega) (by omega) h3
      (by omega)
    simp only [max_def] at h
    split_ifs at h <;> omega
  · exact ⟨b, hab, le_rfl, by omega⟩

/-- Under `Rel4 A`, if the triangles of perimeter at most `P` are `m`-slim and `m ≥ 8 A + 8`, then
they are `(m - 1)`-slim. -/
private theorem Slim.improve {A P m : ℕ} (H : X.Rel4 A) (hm : 8 * A + 8 ≤ m) (hS : X.Slim P m) :
    X.Slim P (m - 1) := by
  obtain ⟨E, hE⟩ : ∃ E, E = A + 40 * m / 1000 := ⟨_, rfl⟩
  have hE5 : 5 * E ≤ m - 1 := by omega
  have hE2 : 2 * E ≤ m := by omega
  intro g₁ g₂ g₃ ℓ₁ ℓ₂ ℓ₃ hg₁ hg₂ hg₃ hP h12 h23 h31 j hj
  have H' := H
  -- the middle claim: a point almost between a point of `g₂` and a point of `g₃`
  have claim : ∀ a ≤ ℓ₂, ∀ b ≤ ℓ₃, ∀ p : X.V,
      X.d (g₂ a) p + X.d p (g₃ b) ≤ X.d (g₂ a) (g₃ b) + 2 * E → X.d p (g₂ a) ≤ 4 * m →
      X.d p (g₃ b) ≤ 4 * m → (ℓ₂ - a) + b + X.d (g₂ a) (g₃ b) ≤ P →
      (∃ k ≤ ℓ₂, X.d p (g₂ k) ≤ m - 1) ∨ (∃ k ≤ ℓ₃, X.d p (g₃ k) ≤ m - 1) := by
    intro a ha b hb p hp hpa hpb hper
    have c1 := X.d_comm p (g₂ a)
    have t0 := X.d_tri (g₂ a) p (g₃ b)
    by_cases hz : ℓ₂ - a ≤ 10 * m
    · -- split at the vertex `z`
      have e1 := hg₂ a ℓ₂ ha le_rfl
      have e2 := hg₃ 0 b (Nat.zero_le _) hb
      have t1 := X.d_tri p (g₂ a) (g₂ ℓ₂)
      have t2 := X.d_tri (g₂ ℓ₂) (g₂ a) (g₃ b)
      have c2 := X.d_comm (g₂ ℓ₂) (g₂ a)
      rcases H.split (40 * m) (c := g₂ ℓ₂) hp (by omega) (by omega) (by omega) (by omega) (by omega)
        (by omega) with h | h
      · obtain ⟨c, -, hc, hd⟩ := H.near (40 * m) hg₂ ha le_rfl (p := p) h (by omega) (by omega)
          (by omega)
        exact Or.inl ⟨c, hc, by omega⟩
      · have u1 := X.d_tri (g₃ 0) (g₂ ℓ₂) p
        have u2 := X.d_tri (g₂ ℓ₂) (g₃ 0) (g₃ b)
        have u3 := X.d_tri (g₂ ℓ₂) (g₂ a) p
        have u4 := X.d_tri (g₃ 0) (g₂ ℓ₂) (g₃ b)
        have c3 := X.d_comm (g₃ 0) (g₂ ℓ₂)
        obtain ⟨c, -, hc, hd⟩ := H.near (40 * m) hg₃ (Nat.zero_le b) hb (p := p) (s := 3 * E)
          (by omega) (by omega) (by omega) (by omega)
        exact Or.inr ⟨c, by omega, by omega⟩
    · -- a point `a'` of `g₂` far from the short side
      obtain ⟨h, hh, hh0, hhℓ⟩ := exists_geo (g₂ a) (g₃ b)
      have hT := hS (fun t => g₂ (a + t)) h (fun t => g₃ (b - t)) (ℓ₂ - a) (X.d (g₂ a) (g₃ b)) b
        (hg₂.shift a ha) hh (hg₃.trunc b hb).rev (by omega)
        (by simp only [Nat.add_zero]; rw [hh0, X.d_self]) (by simpa using hhℓ)
        (by
          simp only [Nat.sub_self]
          rw [show a + (ℓ₂ - a) = ℓ₂ by omega, X.d_comm]; exact h23) (10 * m) (by omega)
      have e1 := hg₂ a (a + 10 * m) (by omega) (by omega)
      have c2 := X.d_comm (g₂ (a + 10 * m)) (g₂ a)
      rcases hT with ⟨k, hk, hd⟩ | ⟨k, hk, hd⟩
      · exfalso
        have e2 := hh 0 k (Nat.zero_le _) hk
        rw [hh0] at e2
        have t1 := X.d_tri (g₂ a) (h k) (g₂ (a + 10 * m))
        have c3 := X.d_comm (h k) (g₂ (a + 10 * m))
        have t2 := X.d_tri (g₂ a) p (g₃ b)
        omega
      · have t1 := X.d_tri p (g₂ a) (g₂ (a + 10 * m))
        have t2 := X.d_tri (g₂ (a + 10 * m)) (g₂ a) (g₃ b)
        have t3 := X.d_tri (g₂ a) p (g₂ (a + 10 * m))
        rcases H.split (40 * m) (c := g₂ (a + 10 * m)) hp (by omega) (by omega) (by omega)
          (by omega) (by omega) (by omega) with h' | h'
        · obtain ⟨c, -, hc, hd'⟩ := H.near (40 * m) hg₂ (by omega : a ≤ a + 10 * m) (by omega)
            (p := p) h' (by omega) (by omega) (by omega)
          exact Or.inl ⟨c, by omega, by omega⟩
        · have c3 := X.d_comm (g₂ (a + 10 * m)) p
          have c4 := X.d_comm (g₃ (b - k)) (g₂ (a + 10 * m))
          have t4 := X.d_tri p (g₂ (a + 10 * m)) (g₃ (b - k))
          have t5 := X.d_tri (g₃ (b - k)) (g₂ (a + 10 * m)) (g₃ b)
          rcases H.split (40 * m) (c := g₃ (b - k)) h' (by omega) (by omega) (by omega) (by omega)
            (by omega) (by omega) with h'' | h''
          · exfalso; omega
          · have c5 := X.d_comm (g₃ (b - k)) p
            obtain ⟨c, -, hc, hd'⟩ := H.near (40 * m) hg₃ (Nat.sub_le b k) hb (p := p) h''
              (by omega) (by omega) (by omega)
            exact Or.inr ⟨c, by omega, by omega⟩
  -- the window around `g₁ j`
  obtain ⟨p, hp⟩ : ∃ p, p = g₁ j := ⟨_, rfl⟩
  rw [← hp]
  -- points of `g₂ ∪ g₃` near the two ends of the window
  have left : ∃ s ≤ j, j - s ≤ 3 * m ∧ (s = 0 ∨ j - s = 3 * m) := by
    by_cases h : j ≤ 3 * m
    · exact ⟨0, by omega, by omega, Or.inl rfl⟩
    · exact ⟨j - 3 * m, by omega, by omega, Or.inr (by omega)⟩
  have right : ∃ t, j ≤ t ∧ t ≤ ℓ₁ ∧ t - j ≤ 3 * m ∧ (t = ℓ₁ ∨ t - j = 3 * m) := by
    by_cases h : ℓ₁ - j ≤ 3 * m
    · exact ⟨ℓ₁, hj, le_rfl, by omega, Or.inl rfl⟩
    · exact ⟨j + 3 * m, by omega, by omega, by omega, Or.inr (by omega)⟩
  obtain ⟨s, hs1, hs2, hs3⟩ := left
  obtain ⟨t, ht1, ht2, ht3, ht4⟩ := right
  have d1 := hg₁ s j hs1 hj
  have d2 := hg₁ j t ht1 ht2
  have d3 := hg₁ s t (by omega) ht2
  rw [← hp] at d1 d2
  -- every point `q` near the left end and `q'` near the right end: `p` is `2 E`-between them
  have mid : ∀ q q' : X.V, X.d (g₁ s) q ≤ m → (s = 0 → X.d (g₁ s) q = 0) →
      X.d (g₁ t) q' ≤ m → (t = ℓ₁ → X.d (g₁ t) q' = 0) →
      X.d p q ≤ E ∨ X.d p q' ≤ E ∨ (X.d q p + X.d p q' ≤ X.d q q' + 2 * E ∧ X.d p q ≤ 4 * m ∧
        X.d p q' ≤ 4 * m) := by
    intro q q' hq hq0 hq' hq0'
    have t1 := X.d_tri p (g₁ s) q
    have t2 := X.d_tri p (g₁ t) q'
    have t3 := X.d_tri (g₁ s) (g₁ t) q'
    have t4 := X.d_tri q (g₁ s) q'
    have c1 := X.d_comm p (g₁ s)
    have c2 := X.d_comm q (g₁ s)
    have c3 := X.d_comm q' (g₁ t)
    have c4 := X.d_comm q p
    have c5 := X.d_comm q' p
    rcases H.split (40 * m) (a := g₁ s) (b := g₁ t) (c := q') (p := p) (s := 0) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h | h
    · rcases H.split (40 * m) (a := g₁ s) (b := q') (c := q) (p := p) h
        (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) with h' | h'
      · rcases hs3 with h3 | h3
        · have := hq0 h3
          left; omega
        · exfalso; omega
      · right; right; omega
    · rcases ht4 with h3 | h3
      · have := hq0' h3
        right; left; omega
      · exfalso; omega
  -- the points near the ends of the window
  have near : ∀ i ≤ ℓ₁, ∃ q, X.d (g₁ i) q ≤ m ∧ ((∃ k ≤ ℓ₂, q = g₂ k) ∨ (∃ k ≤ ℓ₃, q = g₃ k)) := by
    intro i hi
    rcases hS g₁ g₂ g₃ ℓ₁ ℓ₂ ℓ₃ hg₁ hg₂ hg₃ hP h12 h23 h31 i hi with ⟨k, hk, hd⟩ | ⟨k, hk, hd⟩
    · exact ⟨_, hd, Or.inl ⟨k, hk, rfl⟩⟩
    · exact ⟨_, hd, Or.inr ⟨k, hk, rfl⟩⟩
  obtain ⟨q, hq, hq0, hqs⟩ : ∃ q, X.d (g₁ s) q ≤ m ∧ (s = 0 → X.d (g₁ s) q = 0) ∧
      ((∃ k ≤ ℓ₂, q = g₂ k) ∨ (∃ k ≤ ℓ₃, q = g₃ k)) := by
    by_cases h : s = 0
    · subst h
      exact ⟨g₂ 0, by omega, fun _ => h12, Or.inl ⟨0, Nat.zero_le _, rfl⟩⟩
    · obtain ⟨q, h1, h2⟩ := near s (by omega)
      exact ⟨q, h1, fun h' => absurd h' h, h2⟩
  obtain ⟨q', hq', hq0', hqs'⟩ : ∃ q', X.d (g₁ t) q' ≤ m ∧ (t = ℓ₁ → X.d (g₁ t) q' = 0) ∧
      ((∃ k ≤ ℓ₂, q' = g₂ k) ∨ (∃ k ≤ ℓ₃, q' = g₃ k)) := by
    by_cases h : t = ℓ₁
    · subst h
      exact ⟨g₃ ℓ₃, by rw [X.d_comm, h31]; omega, fun _ => by rw [X.d_comm]; exact h31,
        Or.inr ⟨ℓ₃, le_rfl, rfl⟩⟩
    · obtain ⟨q, h1, h2⟩ := near t ht2
      exact ⟨q, h1, fun h' => absurd h' h, h2⟩
  have hfin : ∀ w : X.V, X.d p w ≤ E → ((∃ k ≤ ℓ₂, w = g₂ k) ∨ (∃ k ≤ ℓ₃, w = g₃ k)) →
      (∃ k ≤ ℓ₂, X.d p (g₂ k) ≤ m - 1) ∨ (∃ k ≤ ℓ₃, X.d p (g₃ k) ≤ m - 1) := by
    rintro w hw (⟨k, hk, rfl⟩ | ⟨k, hk, rfl⟩)
    · exact Or.inl ⟨k, hk, by omega⟩
    · exact Or.inr ⟨k, hk, by omega⟩
  rcases mid q q' hq hq0 hq' hq0' with h | h | ⟨h1, h2, h3⟩
  · exact hfin q h hqs
  · exact hfin q' h hqs'
  · have k1 := X.d_comm q p
    have k2 := X.d_comm q' p
    have k3 := X.d_comm q q'
    have k4 := X.d_tri q p q'
    -- perimeter of the smaller triangle
    have per : ∀ a ≤ ℓ₂, ∀ b ≤ ℓ₃, (ℓ₂ - a) + b + X.d (g₂ a) (g₃ b) ≤ P := by
      intro a ha b hb
      have e1 := hg₂ 0 a (Nat.zero_le _) ha
      have e2 := hg₃ b ℓ₃ hb le_rfl
      have e3 := hg₁ 0 ℓ₁ (Nat.zero_le _) le_rfl
      have t1 := X.d_tri (g₂ a) (g₂ 0) (g₃ b)
      have t2 := X.d_tri (g₂ 0) (g₁ 0) (g₃ b)
      have t3 := X.d_tri (g₁ 0) (g₁ ℓ₁) (g₃ b)
      have t4 := X.d_tri (g₁ ℓ₁) (g₃ ℓ₃) (g₃ b)
      have c1 := X.d_comm (g₂ a) (g₂ 0)
      have c2 := X.d_comm (g₂ 0) (g₁ 0)
      have c3 := X.d_comm (g₁ ℓ₁) (g₃ ℓ₃)
      have c4 := X.d_comm (g₃ ℓ₃) (g₃ b)
      omega
    -- both points on the same side
    have same : ∀ (g : ℕ → X.V) (ℓ : ℕ), X.Geo g ℓ → ∀ k k', k ≤ k' → k' ≤ ℓ →
        X.d (g k) p + X.d p (g k') ≤ X.d (g k) (g k') + 2 * E → X.d p (g k) ≤ 4 * m →
        X.d p (g k') ≤ 4 * m → ∃ c ≤ ℓ, X.d p (g c) ≤ m - 1 := by
      intro g ℓ hg k k' hkk hk' h h2 h3
      have c1 := X.d_comm p (g k)
      have t1 := X.d_tri (g k) p (g k')
      obtain ⟨c, -, hc, hd⟩ := H.near (40 * m) hg hkk hk' h (by omega) (by omega) (by omega)
      exact ⟨c, by omega, by omega⟩
    rcases hqs with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hqs' with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · left
      rcases Nat.le_total a b with hab | hab
      · exact same g₂ ℓ₂ hg₂ a b hab hb h1 h2 h3
      · exact same g₂ ℓ₂ hg₂ b a hab ha (by omega) h3 h2
    · exact claim a ha b hb p h1 h2 h3 (per a ha b hb)
    · exact claim b hb a ha p (by omega) h3 h2 (per b hb a ha)
    · right
      rcases Nat.le_total a b with hab | hab
      · exact same g₃ ℓ₃ hg₃ a b hab hb h1 h2 h3
      · exact same g₃ ℓ₃ hg₃ b a hab ha (by omega) h3 h2

/-- Under `Rel4 A`, all triangles are `(8 A + 7)`-slim. -/
private theorem slim_of_rel4 {A : ℕ} (H : X.Rel4 A) (P : ℕ) : X.Slim P (8 * A + 7) := by
  -- triangles of perimeter at most `P` are `P`-slim, and slimness improves down to `8 A + 7`
  have h0 : X.Slim P (P + (8 * A + 7)) := by
    intro g₁ g₂ g₃ ℓ₁ ℓ₂ ℓ₃ hg₁ _ _ hP h12 _ _ j hj
    left
    refine ⟨0, Nat.zero_le _, ?_⟩
    have e := hg₁ 0 j (Nat.zero_le _) hj
    have t := X.d_tri (g₁ j) (g₁ 0) (g₂ 0)
    have c := X.d_comm (g₁ j) (g₁ 0)
    omega
  have key : ∀ k, X.Slim P (P - k + (8 * A + 7)) := by
    intro k
    induction k with
    | zero => exact h0
    | succ k ih =>
      by_cases hk : P ≤ k
      · rw [show P - (k + 1) = P - k by omega]; exact ih
      · have := Slim.improve H (by omega) ih
        rwa [show P - k + (8 * A + 7) - 1 = P - (k + 1) + (8 * A + 7) by omega] at this
  have := key P
  rwa [Nat.sub_self, Nat.zero_add] at this

/-- **From errors proportional to the scale to a uniform constant**: `Rel4 A` implies the four-point
condition with constant `2 (8 A + 7) + 1`. -/
theorem four_of_rel4 {A : ℕ} (H : X.Rel4 A) (x y z w : X.V) :
    X.d x y + X.d z w ≤
      max (X.d x z + X.d y w) (X.d x w + X.d y z) + 2 * (2 * (8 * A + 7) + 1) := by
  classical
  -- slimness of the geodesic from `x` to `y` with respect to a third point
  obtain ⟨g, hg, h0, hℓ⟩ := exists_geo x y
  have slim : ∀ w j, j ≤ X.d x y → X.d x (g j) + X.d (g j) w ≤ X.d x w + 2 * (8 * A + 7) ∨
      X.d w (g j) + X.d (g j) y ≤ X.d w y + 2 * (8 * A + 7) := by
    intro w j hj
    obtain ⟨g₂, hg₂, h2, h2'⟩ := exists_geo x w
    obtain ⟨g₃, hg₃, h3, h3'⟩ := exists_geo w y
    rcases slim_of_rel4 H (X.d x y + X.d x w + X.d w y) g g₂ g₃ _ _ _ hg hg₂ hg₃ le_rfl
      (by rw [h0, h2, X.d_self]) (by rw [h3]; exact h2') (by
        have := X.d_tri (g₃ (X.d w y)) y (g (X.d x y))
        have := X.d_comm y (g (X.d x y))
        omega) j hj with ⟨k, hk, hd⟩ | ⟨k, hk, hd⟩
    · left
      have e1 := hg₂ 0 k (Nat.zero_le _) hk
      have e2 := hg₂ k _ hk le_rfl
      rw [h2] at e1
      have t1 := X.d_tri x (g₂ k) (g j)
      have t2 := X.d_tri (g j) (g₂ k) w
      have t3 := X.d_tri (g₂ k) (g₂ (X.d x w)) w
      have c1 := X.d_comm (g₂ k) (g j)
      omega
    · right
      have e1 := hg₃ 0 k (Nat.zero_le _) hk
      have e2 := hg₃ k _ hk le_rfl
      rw [h3] at e1
      have t1 := X.d_tri w (g₃ k) (g j)
      have t2 := X.d_tri (g j) (g₃ k) y
      have t3 := X.d_tri (g₃ k) (g₃ (X.d w y)) y
      have c1 := X.d_comm (g₃ k) (g j)
      omega
  let P : ℕ → Prop := fun j => X.d x (g j) + X.d (g j) w ≤ X.d x w + 2 * (8 * A + 7)
  have P0 : P 0 := by simp only [P]; rw [h0, X.d_self]; omega
  obtain ⟨j, hj⟩ : ∃ j, j = Nat.findGreatest P (X.d x y) := ⟨_, rfl⟩
  have hPj : P j := hj ▸ Nat.findGreatest_spec (Nat.zero_le _) P0
  have hjℓ : j ≤ X.d x y := hj ▸ Nat.findGreatest_le _
  have hside : X.d w (g j) + X.d (g j) y ≤ X.d w y + 2 * (8 * A + 7) + 2 := by
    rcases Nat.eq_or_lt_of_le hjℓ with h | h
    · have t := X.d_tri w y (g j)
      have c := X.d_comm (g j) y
      rw [← h] at hℓ
      omega
    · have hn : ¬ P (j + 1) := by
        rw [hj]; exact Nat.findGreatest_is_greatest (Nat.lt_succ_self _) (by omega)
      have := (slim w (j + 1) (by omega)).resolve_left hn
      have d := hg j (j + 1) (by omega) (by omega)
      have t1 := X.d_tri w (g (j + 1)) (g j)
      have t2 := X.d_tri (g j) (g (j + 1)) y
      have c := X.d_comm (g (j + 1)) (g j)
      omega
  have d1 := hg 0 j (Nat.zero_le _) hjℓ
  have d2 := hg j _ hjℓ le_rfl
  rw [h0] at d1
  have t0 := X.d_tri (g j) (g (X.d x y)) y
  have t0' := X.d_tri x (g j) y
  simp only [P] at hPj
  have c1 := X.d_comm w (g j)
  have c2 := X.d_comm w y
  have c3 := X.d_comm z y
  have c4 := X.d_comm z (g j)
  have t := X.d_tri z (g j) w
  rcases slim z j hjℓ with h | h
  · refine le_trans ?_ (Nat.add_le_add_right (le_max_left _ _) _)
    omega
  · refine le_trans ?_ (Nat.add_le_add_right (le_max_right _ _) _)
    omega

end PGSpace

end MathlibExt.GroupTheory.SmallCancellation.Internal
