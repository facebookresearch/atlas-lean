/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.Six
import Mathlib.Tactic

/-!
# Correcting end extensions inside a class image

Let `D` be a chart on `A`, `n = 128 * m > 0`, and `F ≤ A` consist of old elements. If `x ∈ A` is
old, satisfies `EndOf F x` and has a new element in `xF`, then for `QuarterAt D m q`, conjugating
`x` by `q` or `q⁻¹` gives the same end of `F`, whose coset consists entirely of old elements.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside DihedralGroup

variable {G Q : Type} [Group G] [Group Q] {π : G →* Q} {A F : Subgroup Q} {n : ℕ}

/-- A dihedral coordinate on a class image, detecting elements with finite-order lifts. -/
structure Chart (π : G →* Q) (n : ℕ) (A : Subgroup Q) where
  tame : IsTame n A
  coord : A →* DihedralGroup n
  unit : ∃ t, coord t = r 1
  old : ∀ x : A, Old π x ↔ coord x = 1 ∨ ∃ i, coord x = sr i

/-- An element of `A` of coordinate `r (32 * m)` (a quarter-turn for `n = 128 * m > 0`) whose
commutators with elements of `A` are central in `A` and have order dividing two. -/
structure QuarterAt (D : Chart π n A) (m : ℕ) (q : Q) : Prop where
  mem : q ∈ A
  angle : D.coord ⟨q, mem⟩ = r (32 * (m : ZMod n))
  change : ∀ s ∈ A, let z := q⁻¹ * s * q * s⁻¹; z * z = 1 ∧ ∀ t ∈ A, Commute z t

namespace Chart

variable (D : Chart π n A)

/-- The dihedral coordinate, extended by the identity outside the subgroup. -/
noncomputable def tag (x : Q) : DihedralGroup n := by
  classical
  exact if hx : x ∈ A then D.coord ⟨x, hx⟩ else 1

/-- Restriction to the given subgroup. -/
private theorem on_A {x : Q} (hx : x ∈ A) : D.tag x = D.coord ⟨x, hx⟩ := by simp [tag, hx]

/-- Multiplicativity on the subgroup. -/
theorem mul {x y : Q} (hx : x ∈ A) (hy : y ∈ A) : D.tag (x * y) = D.tag x * D.tag y := by
  rw [D.on_A (A.mul_mem hx hy), D.on_A hx, D.on_A hy]
  exact map_mul D.coord ⟨x, hx⟩ ⟨y, hy⟩

/-- Compatibility with inversion on the subgroup. -/
theorem inv {x : Q} (hx : x ∈ A) : D.tag x⁻¹ = (D.tag x)⁻¹ := by
  rw [D.on_A (A.inv_mem hx), D.on_A hx]
  exact map_inv D.coord ⟨x, hx⟩

/-- Old elements of `A` are detected by the coordinate. -/
theorem old_iff {x : Q} (hx : x ∈ A) : Old π x ↔ D.tag x = 1 ∨ ∃ i, D.tag x = sr i := by
  rw [D.on_A hx]; exact D.old ⟨x, hx⟩

/-- The coordinate kernel. -/
def core : Subgroup Q := D.coord.ker.map A.subtype

/-- Membership in the coordinate kernel. -/
theorem mem_core {x : Q} : x ∈ D.core ↔ x ∈ A ∧ D.tag x = 1 := by
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a.2, (D.on_A a.2).trans ha⟩
  · rintro ⟨hx, ht⟩
    exact ⟨⟨x, hx⟩, (D.on_A hx).symm.trans ht, rfl⟩

/-- Old elements of `A` normalise the coordinate kernel and square into it. -/
theorem end_core {x : Q} (hx : x ∈ A) (ho : Old π x) : EndOf D.core x := by
  constructor
  · intro f hf
    obtain ⟨hf, e⟩ := D.mem_core.mp hf
    refine D.mem_core.mpr ⟨A.mul_mem (A.mul_mem hx hf) (A.inv_mem hx), ?_⟩
    rw [D.mul (A.mul_mem hx hf) (A.inv_mem hx), D.mul hx hf, D.inv hx, e, mul_one, mul_inv_cancel]
  · refine D.mem_core.mpr ⟨A.mul_mem hx hx, ?_⟩
    rw [D.mul hx hx]
    rcases (D.old_iff hx).mp ho with h | ⟨i, h⟩
    · rw [h, one_mul]
    · rw [h, sr_mul_self]

/-- Two nontrivial old coordinates agree when their product is old. -/
theorem same {x y : Q} (hx : x ∈ A) (hy : y ∈ A) (hxo : Old π x) (hyo : Old π y)
    (hxy : Old π (x * y)) (hx1 : D.tag x ≠ 1) (hy1 : D.tag y ≠ 1) : D.tag x = D.tag y := by
  obtain ⟨i, hi⟩ := ((D.old_iff hx).mp hxo).resolve_left hx1
  obtain ⟨j, hj⟩ := ((D.old_iff hy).mp hyo).resolve_left hy1
  have h := (D.old_iff (A.mul_mem hx hy)).mp hxy
  rw [D.mul hx hy, hi, hj, sr_mul_sr, ← r_zero] at h
  rcases h with h | ⟨k, h⟩
  · have e := sub_eq_zero.mp (r.inj h)
    rw [hi, hj, e]
  · cases h

private theorem different {x y : Q} (hx : x ∈ A) (hy : y ∈ A) (hxo : Old π x)
    (hyo : Old π y) (hxy : ¬ Old π (x * y)) :
    ∃ i j, D.tag x = sr i ∧ D.tag y = sr j ∧ j ≠ i := by
  have h := mt (D.old_iff (A.mul_mem hx hy)).mpr hxy
  rw [D.mul hx hy] at h
  rcases (D.old_iff hx).mp hxo with h1 | ⟨i, hi⟩
  · rw [h1, one_mul] at h; exact (h ((D.old_iff hy).mp hyo)).elim
  rcases (D.old_iff hy).mp hyo with h2 | ⟨j, hj⟩
  · rw [h2, mul_one] at h; exact (h (.inr ⟨i, hi⟩)).elim
  refine ⟨i, j, hi, hj, ?_⟩
  rintro rfl
  exact h (.inl (by rw [hi, hj, sr_mul_self]))

/-- For `n = 128 * m`, a lift of `r (32 * m)` centralising four prescribed elements of the kernel.
-/
theorem quarter {m : ℕ} (hn : n = 128 * m) {a b c d : Q}
    (ha : a ∈ D.core) (hb : b ∈ D.core) (hc : c ∈ D.core) (hd : d ∈ D.core) :
    ∃ q : Q, QuarterAt D m q ∧ Commute q a ∧ Commute q b ∧ Commute q c ∧ Commute q d := by
  obtain ⟨t, ht⟩ := D.unit
  obtain ⟨ha, ea⟩ := D.mem_core.mp ha
  obtain ⟨hb, eb⟩ := D.mem_core.mp hb
  obtain ⟨hc, ec⟩ := D.mem_core.mp hc
  obtain ⟨hd, ed⟩ := D.mem_core.mp hd
  rw [D.on_A ha] at ea
  rw [D.on_A hb] at eb
  rw [D.on_A hc] at ec
  rw [D.on_A hd] at ed
  obtain ⟨q, hq, qa, qb, qc, qd, h⟩ := D.tame.quarter_turn hn D.coord ht ea eb ec ed
  refine ⟨q, ⟨q.2, hq, ?_⟩, qa.map A.subtype, qb.map A.subtype, qc.map A.subtype,
    qd.map A.subtype⟩
  intro s hs
  exact ⟨congrArg Subtype.val (h ⟨s, hs⟩).1, fun v hv => ((h ⟨s, hs⟩).2 ⟨v, hv⟩).map A.subtype⟩

/-- Let `F ≤ A` consist of old elements and `x ∈ A` be old with `¬ OldEnd π F x`. If `u ∈ F` and
`x * u` is old, then `u` lies in the coordinate kernel. -/
theorem trivial_of_old {x u : Q} (hf : F ≤ A) (ho : ∀ f ∈ F, Old π f) (hx : x ∈ A)
    (hxo : Old π x) (hbad : ¬ OldEnd π F x) (hu : u ∈ F) (he : Old π (x * u)) : u ∈ D.core := by
  unfold OldEnd at hbad
  push Not at hbad
  obtain ⟨f, hF, h⟩ := hbad
  obtain ⟨i, j, hi, hj, hne⟩ := D.different hx (hf hF) hxo (ho _ hF) h
  refine D.mem_core.mpr ⟨hf hu, ?_⟩
  by_contra hu1
  have x1 : D.tag x ≠ 1 := by rw [hi, ← r_zero]; intro e; cases e
  have f₁ : D.tag f ≠ 1 := by rw [hj, ← r_zero]; intro e; cases e
  have e := D.same hx (hf hu) hxo (ho _ hu) he x1 hu1
  have e' := D.same (hf hF) (hf hu) (ho _ hF) (ho _ hu) (ho _ (F.mul_mem hF hu)) f₁ hu1
  exact hne (sr.inj (hj.symm.trans ((e'.trans e.symm).trans hi)))

/-- Let `D` be a chart on `A`, `n = 128 * m > 0`, and `F ≤ A` consist of old elements. If `x ∈ A`
is old, satisfies `EndOf F x` and has a new element in `xF`, then for `QuarterAt D m q`,
conjugating `x` by `q` or `q⁻¹` gives the same end of `F`, whose coset consists entirely of old
elements. -/
theorem correct {m : ℕ} (hn : n = 128 * m) (hn0 : 0 < n) {x q : Q} (hq : QuarterAt D m q)
    (hf : F ≤ A) (ho : ∀ f ∈ F, Old π f) (hx : x ∈ A) (hxo : Old π x)
    (hend : EndOf F x) (hbad : ¬ OldEnd π F x) :
    EndOf F (q⁻¹ * x * q) ∧ OldEnd π F (q⁻¹ * x * q) ∧ q * x * q⁻¹ = q⁻¹ * x * q := by
  let z := q⁻¹ * x * q * x⁻¹
  have zz : z * z = 1 := (hq.change x hx).1
  have zc : ∀ t ∈ A, Commute z t := (hq.change x hx).2
  have ez : q⁻¹ * x * q = z * x := by dsimp [z]; group
  have e2 : z * x * (z * x) = x * x := by
    rw [← mul_assoc, mul_assoc z x z, ← (zc _ hx).eq, ← mul_assoc, zz, one_mul]
  refine ⟨⟨?_, by rw [ez, e2]; exact hend.sq⟩, ?_, ?_⟩
  · intro u hu
    have h := hend.act u hu
    rw [ez, show z * x * u * (z * x)⁻¹ = z * (x * u * x⁻¹) * z⁻¹ by group,
      (zc _ (hf h)).eq, mul_inv_cancel_right]
    exact h
  · unfold OldEnd at hbad
    push Not at hbad
    obtain ⟨f, hF, h⟩ := hbad
    obtain ⟨i, j, hi, hj, hne⟩ := D.different hx (hf hF) hxo (ho _ hF) h
    have hf1 : D.tag f ≠ 1 := by rw [hj, ← r_zero]; intro e; cases e
    have he : D.tag (x * f * x⁻¹) = sr (i - (j - i)) := by
      rw [D.mul (A.mul_mem hx (hf hF)) (A.inv_mem hx), D.mul hx (hf hF), D.inv hx, hi, hj,
        inv_sr, sr_mul_sr, r_mul_sr]
    have hg1 : D.tag (x * f * x⁻¹) ≠ 1 := by rw [he, ← r_zero]; intro e; cases e
    have hfx := hend.act _ hF
    have equal := D.same (hf hfx) (hf hF) (ho _ hfx) (ho _ hF) (ho _ (F.mul_mem hfx hF)) hg1 hf1
    rw [he, hj] at equal
    have zero : j - i + (j - i) = 0 := by linear_combination -(sr.inj equal)
    have half := half_eq_of_sq hn hn0 (sub_ne_zero.mpr hne) zero
    have hm := hq.mem
    have hqx := A.mul_mem (A.mul_mem (A.inv_mem hm) hx) hm
    have tag' : D.tag (q⁻¹ * x * q) = sr j := by
      rw [D.mul (A.mul_mem (A.inv_mem hm) hx) hm, D.mul (A.inv_mem hm) hx, D.inv hm,
        D.on_A hm, hq.angle, hi, inv_r, r_mul_sr, sr_mul_r]
      congr 1; linear_combination -half
    intro u hu
    apply (D.old_iff (A.mul_mem hqx (hf hu))).mpr
    rw [D.mul hqx (hf hu), tag']
    by_cases h0 : D.tag u = 1
    · exact .inr ⟨j, by rw [h0, mul_one]⟩
    have h' := D.same (hf hu) (hf hF) (ho _ hu) (ho _ hF) (ho _ (F.mul_mem hu hF)) h0 hf1
    exact .inl (by rw [h', hj, sr_mul_self])
  · have h : x = z * (q * x * q⁻¹) := by
      calc x = q * (q⁻¹ * x * q) * q⁻¹ := by group
        _ = z * (q * x * q⁻¹) := by rw [ez, ← mul_assoc, ← (zc _ hq.mem).eq]; group
    rw [ez]
    exact (show z * x = q * x * q⁻¹ from by
      calc z * x = z * (z * (q * x * q⁻¹)) := congrArg (z * ·) h
        _ = _ := by rw [← mul_assoc z z, zz, one_mul]).symm

end Chart
end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
