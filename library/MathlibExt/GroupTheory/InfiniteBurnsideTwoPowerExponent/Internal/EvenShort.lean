/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent.Internal.EvenQuotient
import Mathlib.Tactic
import Mathlib.Algebra.Order.Archimedean.Basic

/-!
# Translation lengths in the quotient by the relators, exponent `2 ^ k`

Every element of the quotient of a stage of exponent `n = 2 ^ k` by its relators either has
`n`-th power `1` or moves every point linearly in the number of its powers.

The overlap test uses membership in `elemOf h` rather than commutation with `h`.

The quotient estimates are for a full stage with `ESConst`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent

open MathlibExt.GroupTheory.BoundedBurnside

variable {Γ : Type*} [Group Γ] {d : Γ → Γ → ℝ} {n : ℕ} {L Δ τ ρ : ℝ}

/-- The axis points of a class are axis points of its elements. -/
theorem cax_subset_ax {E : Subgroup Γ} {p : Γ} (hp : p ∈ cax n d E) :
    p ∈ ax d E := by
  obtain ⟨w, hw, j, -, h⟩ := hp
  exact ⟨w ^ j, E.pow_mem hw.mem j, h⟩

/-- **The relators of a class.** In a stage, the `n`-th power of the unit translation of a class is
a relator. -/
theorem EStageFull.pow_t_mem_rel (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ)
    {E : Subgroup Γ} (hE : IsEClass d n L E) {θ : E →* DihedralGroup 0} {P : Type*} [Group P]
    {ψ : E →* P} (hP : IsTame n P) (hψ : ∀ f, θ f = 1 → ψ f = 1 → f = 1) {t : E}
    (ht : θ t = DihedralGroup.r 1) : (t : Γ) ^ n ∈ rel d n L := by
  have hL := hC.L_ge
  have H := hS.lhyp
  have hE' := hE
  obtain ⟨u, p, hp, hu, hEu⟩ := hE'
  have huE : u ∈ E := hEu ▸ mem_elemOf_self u
  have huinf := hS.toEStage.pow_ne_one_of_lox hC.τ_pos hu
  obtain ⟨w₀, hw₀⟩ := (hS.canon E hE).exists_classAxis hC.pos
  have hcu : Commute u w₀ := (hw₀.comm u huE huinf).symm
  have htinf : ∀ k : ℕ, 0 < k → (t : Γ) ^ k ≠ 1 := by
    intro k hk e
    have e' : t ^ k = 1 := Subtype.ext (by simpa using e)
    have := congrArg θ e'
    rw [map_pow, ht, map_one] at this
    exact (orderOf_eq_zero_iff'.1 DihedralGroup.orderOf_r_one k hk) this
  have hct : Commute (t : Γ) w₀ := (hw₀.comm t t.2 htinf).symm
  obtain ⟨p', j, hj, h1⟩ := hS.eax_nonempty hC hp hu hw₀.lox hcu
  have h2 := h1.disp_le H (by norm_num) (hcu.pow_right j) p
  obtain ⟨i, hi⟩ := h1.euclid H (by norm_num) (h1.commute H (hct.pow_right j)) (hcu.pow_right j)
    hC.τ_pos (hS.toEStage.lox_of_ne hu p')
  set v := u ^ (-i) * (t : Γ) with hv
  have hvs : d p' (v * p') ≤ L := by
    have e := H.dist_zpow u (-i) (u ^ i * p') ((t : Γ) * p')
    rw [← mul_assoc, ← zpow_add, neg_add_cancel, zpow_zero, one_mul, ← mul_assoc] at e
    rw [hv]
    linarith
  have hvrel : v ^ n ∈ rel d n L := Subgroup.subset_closure ⟨v, ⟨p', hvs⟩, rfl⟩
  have hurel : u ^ n ∈ rel d n L := Subgroup.subset_closure ⟨u, ⟨p, hp⟩, rfl⟩
  -- `t ^ n = v ^ n * (u ^ n) ^ i`, compared through `θ` and `ψ`
  set U : E := ⟨u, huE⟩ with hU
  have hUinf : ∀ k : ℕ, 0 < k → U ^ k ≠ 1 := fun k hk e => huinf k hk (by
    simpa [hU] using congrArg Subtype.val e)
  obtain ⟨a, ha⟩ : ∃ a : ZMod 0, θ U = DihedralGroup.r a := by
    rcases hθ : θ U with a | a
    · exact ⟨a, rfl⟩
    · exfalso
      have h2' : θ (U ^ 2) = θ 1 := by
        rw [map_pow, hθ, pow_two, DihedralGroup.sr_mul_self, map_one]
      have := IsCanonical.pow_eq_of_theta hP hψ h2'
      rw [one_pow, ← pow_mul] at this
      exact hUinf (2 * n) (by have := hC.pos; omega) this
  set V : E := U ^ (-i) * t with hV
  have key : t ^ n = V ^ n * (U ^ n) ^ i := by
    have hx := hψ (t ^ n * (V ^ n * (U ^ n) ^ i)⁻¹)
      (by
        simp only [hV, map_mul, map_inv, map_pow, map_zpow, ht, ha,
          DihedralGroup.r_pow, DihedralGroup.r_zpow, DihedralGroup.r_mul_r, DihedralGroup.inv_r]
        rw [← DihedralGroup.r_zero]
        congr 1
        push_cast
        ring)
      (by simp only [map_mul, map_inv, map_pow, map_zpow, hP.pow_eq_one, one_zpow, mul_one,
        inv_one])
    exact mul_inv_eq_one.1 hx
  have key' : (t : Γ) ^ n = v ^ n * (u ^ n) ^ i := by
    have := congrArg Subtype.val key
    simpa [hV, hU, hv] using this
  rw [key']
  exact mul_mem hvrel (zpow_mem hurel i)

/-- In a stage, the `n`-th power of every element of a class is a relator, when `n` is even. -/
private theorem EStageFull.pow_mem_rel (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ)
    (hn : Even n)
    {E : Subgroup Γ} (hE : IsEClass d n L E) {g : Γ} (hg : g ∈ E) : g ^ n ∈ rel d n L := by
  obtain ⟨θ, ⟨t, ht⟩, P, _, ψ, hP, hψ⟩ := hS.canon E hE
  obtain ⟨k, hk⟩ := IsCanonical.pow_mem_zpowers hP hψ hn ht ⟨g, hg⟩
  have hk' : ((t : Γ) ^ n) ^ k = g ^ n := by simpa using congrArg Subtype.val hk
  rw [← hk']
  exact zpow_mem (hS.pow_t_mem_rel hC hE hP hψ ht) k

namespace EStageFull

section Rotate

variable (hS : EStageFull n L Δ τ d) (hC : EConst n L Δ τ)
include hS hC

/-- Comparison of the two directions of translation by an element of the axis subgroup of a class.
-/
theorem axis_rot {E : Subgroup Γ} (hE : IsEClass d n L E) {p q r : Γ} (hp : p ∈ cax n d E)
    (hq : q ∈ cax n d E) (hr : r ∈ axisSubgroup E) : ∃ e : Γ, (e = r ∨ e = r⁻¹) ∧
      d p (e * q) ≤ |d p q - d p (r * p)| + 2000 := by
  have H := hS.lhyp
  obtain ⟨w₀, hw₀⟩ := (hS.canon E hE).exists_classAxis hC.pos
  obtain ⟨j, hp', hq', -⟩ := hS.common_axis hC hw₀.lox hw₀.comm (cax_subset_ax hp)
    (cax_subset_ax hq) 0
  set w := w₀ ^ j
  have hrw : Commute r w :=
    (hr.2 w₀ hw₀.mem (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hw₀.lox)).pow_right j
  have hn := H.hyp.nonneg p (r * p)
  obtain ⟨K, hK⟩ := OnAx.mid' H w (s := 164) (by norm_num) (max (d p p) (max (d q p)
    (d (r⁻¹ * q) p))) (d p (r * p) + 1000)
  obtain ⟨a1, a2, a3⟩ := hK p p hp' (le_max_left _ _) K le_rfl
  obtain ⟨b1, b2, b3⟩ := hK q p hq' ((le_max_left _ _).trans (le_max_right _ _)) K le_rfl
  obtain ⟨c1, c2, c3⟩ := hK (r⁻¹ * q) p (hq'.commute H hrw.inv_left)
    ((le_max_right _ _).trans (le_max_right _ _)) K le_rfl
  set X := w ^ (-(K : ℤ)) * p
  set Y := w ^ (K : ℤ) * p
  have hX : d X (r * X) ≤ d p (r * p) := (H.commute_dist hrw _ _).le
  have hY : d Y (r * Y) ≤ d p (r * p) := (H.commute_dist hrw _ _).le
  have sh := fun {v : Γ} (h1 : d p (r * p) + 1000 ≤ d X v) (h2 : d p (r * p) + 1000 ≤ d v Y)
      (h3 : d X v + d v Y ≤ d X Y + (164 + 8)) =>
    H.hyp.shift (v := v) (v' := r * v) hX hY (H.inv _ _ _) (H.inv _ _ _) (H.inv _ _ _) h3
      (by linarith) (by linarith)
  obtain ⟨p1, p2, p3⟩ := sh a1 a2 a3
  obtain ⟨q1, q2, q3⟩ := sh b1 b2 b3
  obtain ⟨r1, r2, r3⟩ := sh c1 c2 c3
  rw [mul_inv_cancel_left] at r1 r2 r3
  have k1 := H.hyp.close (x := X) (y := Y) (a := p) (b := r * q) (e := 176)
    (by linarith) (by linarith)
  have k2 := H.hyp.close (x := X) (y := Y) (a := p) (b := r⁻¹ * q) (e := 176)
    (by linarith) (by linarith)
  have k3 := H.hyp.close (x := X) (y := Y) (a := p) (b := q) (e := 176)
    (by linarith) (by linarith)
  have k4 := H.hyp.close (x := X) (y := Y) (a := p) (b := r * p) (e := 176)
    (by linarith) (by linarith)
  have t1 := H.hyp.tri X p q
  have t2 := H.hyp.tri X q p
  have t3 := H.hyp.tri X p (r * p)
  have t4 := H.hyp.tri X (r * p) p
  have e1 := H.hyp.symm q p
  have e2 := H.hyp.symm (r * p) p
  have key : d p (r * q) ≤ |d p q - d p (r * p)| + 2000 ∨
      d p (r⁻¹ * q) ≤ |d p q - d p (r * p)| + 2000 := by
    have f₁ := le_abs_self (d p q - d p (r * p))
    have f₂ := neg_abs_le (d p q - d p (r * p))
    rcases abs_cases (d X p - d X q) with ⟨g3, g3'⟩ | ⟨g3, g3'⟩ <;>
    rcases abs_cases (d X p - d X (r * p)) with ⟨g4, g4'⟩ | ⟨g4, g4'⟩ <;>
    rw [g3] at k3 <;> rw [g4] at k4
    · right
      rcases abs_cases (d X p - d X (r⁻¹ * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k2 <;> linarith
    · left
      rcases abs_cases (d X p - d X (r * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k1 <;> linarith
    · left
      rcases abs_cases (d X p - d X (r * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k1 <;> linarith
    · right
      rcases abs_cases (d X p - d X (r⁻¹ * q)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;> rw [g] at k2 <;> linarith
  rcases key with h | h
  · exact ⟨r, .inl rfl, h⟩
  · exact ⟨r⁻¹, .inr rfl, h⟩

omit hC in
/-- Axis criterion near a minimum of displacement. -/
theorem onAx_of_min {h x : Γ} (hx : 100 ≤ d x (h * x))
    (hmin : ∀ y, d x (h * x) ≤ d y (h * y) + 1) : OnAx d 40 h x := by
  have H := hS.lhyp
  obtain ⟨m, h1, h2⟩ := hS.geo x (h * x) (d x (h * x) / 2) (by linarith) (by linarith)
  have h3 := hmin m
  rw [abs_le] at h1
  have e1 : d (h * x) (h * m) = d x m := H.inv _ _ _
  have e2 : d (h * x) (h ^ 2 * x) = d x (h * x) := by rw [pow_two, mul_assoc, H.inv]
  have e3 : d (h * m) (h ^ 2 * x) = d m (h * x) := by rw [pow_two, mul_assoc, H.inv]
  have e4 := H.hyp.symm (h * m) (h * x)
  have e5 := H.hyp.symm (h ^ 2 * x) (h * x)
  have e6 := H.hyp.symm (h ^ 2 * x) (h * m)
  have e7 := H.hyp.symm m x
  have e8 := H.hyp.symm (h * x) m
  have e9 := H.hyp.symm (h * x) x
  refine ⟨by linarith, ?_⟩
  rcases H.hyp.four m x (h * m) (h * x) with a | a
  · linarith
  · rcases H.hyp.four x (h ^ 2 * x) (h * m) (h * x) with b | b <;> linarith

end Rotate

section Min

variable (hS : EStageFull n L Δ τ d) (hC : ESConst n L Δ τ ρ)
include hS hC

/-- For `OnAx d 40 h x` with displacement at least `L` and `h` outside the class, bound the
projection along `x,h ^ m * x`; the bound in terms of rotation displacement further assumes
minimal displacement up to `1` over points and relator lifts. -/
theorem overlap_min {h x : Γ} (hax : OnAx d 40 h x) (hx : L ≤ d x (h * x)) {E : Subgroup Γ}
    (hE : IsEClass d n L E) (hhE : h ∉ E) (m : ℕ) {y y' : Γ} (hy : y ∈ cax n d E)
    (hy' : y' ∈ cax n d E) :
    tw d x (h ^ m * x) y y' ≤ d x (h * x) + 8 * Δ ∧
      ((∀ k ∈ rel d n L, ∀ y, d x (h * x) ≤ d y (k * h * y) + 1) →
        ∀ r ∈ rotE d n L E, r ≠ 1 → ∀ p ∈ cax n d E,
          tw d x (h ^ m * x) y y' ≤ d p (r * p) / 2 + 10 * Δ) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have H := hS.lhyp
  by_cases hb : tw d x (h ^ m * x) y y' ≤ 8 * Δ
  · refine ⟨by linarith, fun _ r hr hr1 p _ => ?_⟩
    have := hS.le_rot hC hE hr hr1 p
    linarith
  push Not at hb
  obtain ⟨m₁, p₁, a1, a2, a3, a4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := x) (q := h ^ m * x)
    (t := pos d x (h ^ m * x) y + 2) le_rfl (by unfold tw at hb; linarith)
  obtain ⟨m₂, p₂, b1, b2, b3, b4⟩ := hS.cexists_pass hC.toEConst hy hy' (p := x) (q := h ^ m * x)
    (t := pos d x (h ^ m * x) y' - 2) (by unfold tw at hb; linarith) le_rfl
  -- the line of `h`
  obtain ⟨K, hK⟩ := OnAx.mid' H h (s := 40) (by norm_num) (max (d x x) (d (h ^ m * x) x))
    (2 * d x (h * x) + 2 * d x (h ^ m * x) + 1000)
  obtain ⟨c1, c2, c3⟩ := hK x x hax (le_max_left _ _) K le_rfl
  obtain ⟨-, -, c6⟩ := hK (h ^ m * x) x (hax.commute H ((Commute.refl h).pow_left m))
    (le_max_right _ _) K le_rfl
  have line : ∀ i : ℕ, d (h ^ (-(K : ℤ)) * x) (h ^ i * x) = d x (h ^ (K + i) * x) := fun i => by
    have := H.dist_zpow h K (h ^ (-(K : ℤ)) * x) (h ^ i * x)
    rw [← mul_assoc, ← zpow_add, add_neg_cancel, zpow_zero, one_mul, zpow_natCast, ← mul_assoc,
      ← pow_add] at this
    exact this.symm
  have l0 := line 0
  have l1 := line 1
  have l2 := line m
  rw [pow_zero, one_mul, add_zero] at l0
  rw [pow_one] at l1
  have la := hax.line_add H K 1
  have lb := hax.line_add H K m
  rw [pow_one] at la
  set X := h ^ (-(K : ℤ)) * x with hX
  set Z := h ^ (K : ℤ) * x with hZ
  set z := h ^ m * x with hz
  have hℓ := H.hyp.nonneg x (h * x)
  have hzn := H.hyp.nonneg x z
  have hXh : d X (h * X) ≤ d x (h * x) := (H.commute_dist (Commute.refl h) _ _).le
  have hZh : d Z (h * Z) ≤ d x (h * x) := (H.commute_dist (Commute.refl h) _ _).le
  obtain ⟨-, x2, x3⟩ := H.hyp.shift (v := x) (v' := h * x) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) c3 (by linarith) (by linarith)
  have x4 := H.hyp.tri X x (h * x)
  -- positions on the line of points of the segment `[x, z]`
  have onl : ∀ v, d x v + d v z ≤ d x z + 1 → d X v + d v Z ≤ d X Z + 100 ∧
      d X x + d x v - 45 ≤ d X v ∧ d X v ≤ d X x + d x v := fun v hv => by
    have t1 := H.hyp.tri X v z
    have t2 := H.hyp.tri X x v
    have t3 := H.hyp.tri v z Z
    have t4 := H.hyp.tri X x z
    exact ⟨by linarith, by linarith, t2⟩
  obtain ⟨m1, m1', m1''⟩ := onl m₁ a1
  obtain ⟨m2, m2', m2''⟩ := onl m₂ b1
  have n1 := H.hyp.nonneg m₁ z
  have n2 := H.hyp.nonneg m₂ z
  have t1 := H.hyp.tri x m₁ Z
  have t2 := H.hyp.tri x m₂ Z
  have n3 := H.hyp.nonneg x m₁
  have n4 := H.hyp.nonneg x m₂
  obtain ⟨u1, u2, u3⟩ := H.hyp.shift (v := m₁) (v' := h * m₁) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) m1 (by linarith) (by linarith)
  obtain ⟨w1, w2, w3⟩ := H.hyp.shift (v := m₂) (v' := h * m₂) hXh hZh (H.inv _ _ _) (H.inv _ _ _)
    (H.inv _ _ _) m2 (by linarith) (by linarith)
  rw [abs_le] at a2 b2
  have hb' := hb
  unfold tw at hb hb' ⊢
  -- a point of the line between two others lies on the segment between them
  have btw : ∀ {a b c : Γ}, d X a + d a Z ≤ d X Z + 104 → d X b + d b Z ≤ d X Z + 104 →
      d X c + d c Z ≤ d X Z + 104 → d X a ≤ d X b + 200 → d X b ≤ d X c + 200 →
      d a b + d b c ≤ d a c + 1000 ∧ d X c - d X a ≤ d a c ∧ d a b ≤ |d X a - d X b| + 106 := by
    intro a b c ha hb hc h1 h2
    have k1 := H.hyp.close ha hb
    have k2 := H.hyp.close hb hc
    have t := H.hyp.tri X a c
    have n := H.hyp.nonneg a c
    refine ⟨?_, by linarith, by linarith⟩
    rcases abs_cases (d X a - d X b) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
    rcases abs_cases (d X b - d X c) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
    rw [g] at k1 <;> rw [f] at k2 <;> linarith
  have hfirst : pos d x z y' - pos d x z y ≤ d x (h * x) + 8 * Δ := by
    by_contra hcon
    push Not at hcon
    obtain ⟨u, p, hp, hu, rfl⟩ := hE
    have hdis : ∀ q ∈ cax n d (elemOf u), d q (u * q) ≤ L + 50 := fun q hq =>
      hS.disp_le_on_cax (mem_elemOf_self u) (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hu) hp hq
    have hnear : ∀ {v q : Γ}, q ∈ cax n d (elemOf u) → d v q ≤ 357 →
        d v (u * v) ≤ L + 1000 := fun {v q} hq hvq => by
      have t1 := H.hyp.tri v q (u * v)
      have t2 := H.hyp.tri q (u * q) (u * v)
      have e1 := H.inv u q v
      have e2 := H.hyp.symm q v
      linarith [hdis q hq]
    have v1 := hnear a3 a4
    have v2 := hnear b3 b4
    have conj : ∀ v : Γ, d (h * v) (h * u * h⁻¹ * (h * v)) = d v (u * v) := fun v => by
      rw [show h * u * h⁻¹ * (h * v) = h * (u * v) by group, H.inv]
    obtain ⟨s1, s2, -⟩ := btw (a := m₁) (b := h * m₁) (c := m₂) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    obtain ⟨s3, s4, -⟩ := btw (a := h * m₁) (b := m₂) (c := h * m₂) (by linarith) (by linarith)
      (by linarith) (by linarith) (by linarith)
    have f₁ := H.hyp.convex v1 v2 (H.inv _ _ _) (H.inv _ _ _) s1
    have f₂ := H.hyp.convex (p := h * m₁) (q := h * m₂) (m := m₂)
      ((conj m₁).le.trans v1) ((conj m₂).le.trans v2) (H.inv _ _ _) (H.inv _ _ _) s3
    have t3 := H.hyp.tri X (h * m₁) m₂
    have hcomm := hS.overlapE (h * u * h⁻¹) u (h * m₁) m₂ (by rw [conj]; linarith) (by linarith)
      (by linarith) (by linarith) (by linarith) hu
    exact hhE (hS.toEStage.mem_elemOf_of_conj hC.pos hC.τ_pos hcomm)
  refine ⟨hfirst, fun hmin r hr hr1 p hp => ?_⟩
  by_contra hcon
  push Not at hcon
  have hrA := rotE_le_axisSubgroup (d := d) (L := L) (hS.canon E hE) hC.even hC.pos hr
  have hR := hS.le_rot hC hE hr hr1 p₁
  have hRp : d p₁ (r * p₁) ≤ d p (r * p) + 50 := by
    obtain ⟨w', hw', j', -, h1⟩ := a3
    have hc : Commute r (w' ^ j') :=
      (hrA.2 w' hw'.mem (hS.toEStage.pow_ne_one_of_lox hC.τ_pos hw'.lox)).pow_right j'
    have := h1.disp_le H (by norm_num) hc p
    linarith
  -- a point `q` of `[m₁, h * m₁]` near the axis and far from `m₁`
  obtain ⟨q, q', hq', hqq, hq1, hq2, hq3⟩ : ∃ q q', q' ∈ cax n d E ∧ d q q' ≤ 3000 ∧
      d X q + d q Z ≤ d X Z + 104 ∧ d X q ≤ d X (h * m₁) + 200 ∧
      d X m₁ + (pos d x z y' - pos d x z y) - 8 * Δ - 1000 ≤ d X q := by
    rcases le_total (d X m₂) (d X (h * m₁)) with hc | hc
    · exact ⟨m₂, p₂, b3, by linarith, by linarith, by linarith, by linarith⟩
    · obtain ⟨s1, -, -⟩ := btw (a := m₁) (b := h * m₁) (c := m₂) (by linarith) (by linarith)
        (by linarith) (by linarith) (by linarith)
      have t1 := H.hyp.tri p₁ m₁ (h * m₁)
      have t2 := H.hyp.tri (h * m₁) m₂ p₂
      have t3 := H.hyp.tri m₁ p₁ m₂
      have t4 := H.hyp.tri p₁ p₂ m₂
      have e1 := H.hyp.symm p₁ m₁
      have e2 := H.hyp.symm p₂ m₂
      obtain ⟨q', h1, h2⟩ := hS.cax_quasiconvex hC.toEConst a3 b3 (m := h * m₁) (e := 2500)
        (by norm_num) (by linarith)
      exact ⟨h * m₁, q', h1, by linarith, by linarith, by linarith, by linarith⟩
  obtain ⟨e, he, hrot⟩ := hS.axis_rot hC.toEConst hE a3 hq' hrA
  have heK : e ∈ rel d n L := by
    rcases he with rfl | rfl
    · exact rotE_le E hr
    · exact inv_mem (rotE_le E hr)
  have hm := hmin e heK m₁
  obtain ⟨-, -, s1⟩ := btw (a := q) (b := h * m₁) (c := h * m₁) hq1 (by linarith) (by linarith)
    hq2 (by linarith)
  have t1 := H.hyp.tri m₁ p₁ (e * h * m₁)
  have t2 := H.hyp.tri p₁ (e * q') (e * h * m₁)
  have t3 := H.hyp.tri (e * q') (e * q) (e * h * m₁)
  have e1 : d (e * q') (e * q) = d q q' := by rw [H.inv, H.hyp.symm]
  have e2 : d (e * q) (e * h * m₁) = d q (h * m₁) := by rw [mul_assoc, H.inv]
  have t4 := H.hyp.tri X m₁ q
  have t5 := H.hyp.tri m₁ p₁ q
  have t6 := H.hyp.tri p₁ q' q
  have e3 := H.hyp.symm q' q
  have s2 := H.hyp.close (x := X) (y := Z) (a := m₁) (b := q) (e := 104) (by linarith) hq1
  have t7 := H.hyp.tri p₁ m₁ q'
  have t8 := H.hyp.tri m₁ q q'
  have e4 := H.hyp.symm p₁ m₁
  rw [abs_sub_comm, abs_of_nonneg (by linarith)] at s2
  rcases abs_cases (d X q - d X (h * m₁)) with ⟨g, g'⟩ | ⟨g, g'⟩ <;>
  rcases abs_cases (d p₁ q' - d p₁ (r * p₁)) with ⟨f, f'⟩ | ⟨f, f'⟩ <;>
  rw [g] at s1 <;> rw [f] at hrot <;> linarith

/-- Power dichotomy in the quotient. -/
theorem lox_quotient (h : Γ) : h ^ n ∈ rel d n L ∨
    ∀ (q : Γ) (m : ℕ), L / 4 * m ≤ edq d n L ρ q (h ^ m * q) := by
  have hL := hC.L_ge
  have hΔ := hC.Δ_ge
  have hρ := hC.ρ_ge
  have hT := hC.T_ge
  have hρ0 : 0 ≤ ρ := by linarith
  have H := hS.lhyp
  have hN := rel_normal (n := n) (L := L) H
  -- powers of the lifts of `h` are lifts of the powers of `h`
  have hpow : ∀ k ∈ rel d n L, ∀ m : ℕ, ∃ k' ∈ rel d n L, (k * h) ^ m = k' * h ^ m := by
    intro k hk m
    induction m with
    | zero => exact ⟨1, one_mem _, by simp⟩
    | succ m ih =>
      obtain ⟨k', hk', e⟩ := ih
      refine ⟨k' * (h ^ m * k * (h ^ m)⁻¹), mul_mem hk' (hN.conj_mem k hk _), ?_⟩
      rw [pow_succ, e, pow_succ]
      group
  by_cases hsh : ∃ k ∈ rel d n L, ∃ x, d x (k * h * x) ≤ L
  · left
    obtain ⟨k, hk, x, hx⟩ := hsh
    obtain ⟨k', hk', e⟩ := hpow k hk n
    have h1 : (k * h) ^ n ∈ rel d n L := Subgroup.subset_closure ⟨_, ⟨x, hx⟩, rfl⟩
    rw [e] at h1
    exact (Subgroup.mul_mem_cancel_left _ hk').1 h1
  push Not at hsh
  -- a lift of almost minimal displacement
  obtain ⟨⟨k, x⟩, hmin⟩ := exists_lt_of_ciInf_lt (show (⨅ p : rel d n L × Γ,
    d p.2 (p.1 * h * p.2)) < (⨅ p : rel d n L × Γ, d p.2 (p.1 * h * p.2)) + 1 by linarith)
  have hmin' : ∀ k' ∈ rel d n L, ∀ y, d x (k * h * x) ≤ d y (k' * (k * h) * y) + 1 := by
    intro k' hk' y
    have := ciInf_le (f := fun p : rel d n L × Γ => d p.2 (p.1 * h * p.2))
      ⟨0, by rintro _ ⟨p, rfl⟩; exact H.hyp.nonneg _ _⟩ (⟨k', hk'⟩ * k, y)
    simp only [Subgroup.coe_mul, ← mul_assoc] at this hmin ⊢
    linarith
  set g := (k : Γ) * h with hg
  have hgx := hsh k k.2 x
  by_cases hcl : ∃ E, IsEClass d n L E ∧ g ∈ E
  · left
    obtain ⟨E, hE, hgE⟩ := hcl
    obtain ⟨k', hk', e⟩ := hpow k k.2 n
    have h1 := hS.pow_mem_rel hC.toEConst hC.even hE hgE
    rw [hg, e] at h1
    exact (Subgroup.mul_mem_cancel_left _ hk').1 h1
  right
  push Not at hcl
  have hax : OnAx d 40 g x := hS.onAx_of_min (by linarith) fun y => by
    simpa using hmin' 1 (one_mem _) y
  -- the segments of the line of `g` are shortest in the quotient
  have hred : ∀ m : ℕ, edc d n L ρ x (g ^ m * x) ≤ edq d n L ρ x (g ^ m * x) := fun m =>
    le_edq fun k' hk' => hS.reduced_le hC (fun E r hE hr hr1 => by
      obtain ⟨p, hp⟩ := hS.cax_nonempty hC.toEConst hE
      refine ⟨p, hp, fun y hy y' hy' => ?_⟩
      have h1 := (hS.overlap_min hC hax hgx.le hE (hcl E hE) m hy hy').2 hmin' r hr hr1 p hp
      have h2 := hS.le_rot hC hE hr hr1 p
      linarith) hk'
  -- they have linearly growing coned-off length
  have hgrow : ∀ m : ℕ, (d x (g * x) - 42) * m ≤ d x (g ^ m * x) := fun m => by
    have h1 := H.hyp.grow_linear (H.homog g x) (κ := d x (g * x) - 42) (by linarith) (by
      simp only [zpow_zero, one_mul, zpow_one]
      have := hax.line
      rw [show (2 : ℤ) = ((2 : ℕ) : ℤ) by rfl, zpow_natCast]
      linarith) m
    simpa only [zpow_zero, one_mul, zpow_natCast] using h1
  have hlow : ∀ m : ℕ, L / 4 * m ≤ edc d n L ρ x (g ^ m * x) := by
    intro m
    set ℓ := d x (g * x) with hℓ
    set z := g ^ m * x with hz
    obtain ⟨s, hs⟩ : ∃ s, s = min 1 (2 * ρ / (ℓ + 8 * Δ)) := ⟨_, rfl⟩
    have hs1 : s ≤ 1 := by rw [hs]; exact min_le_left _ _
    have hs2 : s * (ℓ + 8 * Δ) ≤ 2 * ρ := by
      rw [← le_div_iff₀ (by linarith), hs]; exact min_le_right _ _
    have hs0 : 0 ≤ s := by
      rw [hs]; exact le_min zero_le_one (div_nonneg (by linarith) (by linarith))
    have h1 := le_df (C := econes d n L) (ρ := ρ) (d := d) (F := fun u => s * pos d x z u)
      (fun u v => by
        have t1 := H.hyp.tri x u v
        have t2 := H.hyp.tri z v u
        have e := H.hyp.symm v u
        have h2 : pos d x z v - pos d x z u ≤ d u v := by unfold pos; linarith
        have h3 := H.hyp.nonneg u v
        nlinarith) (fun A hA u hu v hv => by
        obtain ⟨E₀, hE₀, rfl⟩ := hA
        rw [← hS.cax_eq_ax hC.pos] at hu hv
        have h2 := (hS.overlap_min hC hax hgx.le hE₀ (hcl E₀ hE₀) m hu hv).1
        unfold tw at h2
        nlinarith) x z
    have e1 : pos d x z z = d x z := by unfold pos; rw [H.hyp.self]; ring
    have e2 : pos d x z x = 0 := by
      unfold pos; rw [H.hyp.self, H.hyp.symm z x]; ring
    rw [e1, e2, mul_zero, sub_zero] at h1
    refine le_trans ?_ h1
    have h2 := hgrow m
    have hm : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have h3 : L / 4 ≤ s * (ℓ - 42) := by
      rw [hs]
      rcases min_cases 1 (2 * ρ / (ℓ + 8 * Δ)) with ⟨a, -⟩ | ⟨a, -⟩ <;> rw [a]
      · linarith
      · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
        nlinarith
    calc L / 4 * m ≤ s * (ℓ - 42) * m := mul_le_mul_of_nonneg_right h3 hm
      _ = s * ((ℓ - 42) * m) := by ring
      _ ≤ s * d x z := mul_le_mul_of_nonneg_left h2 hs0
  -- any other base point
  intro q m
  have hq : ∀ N : ℕ, L / 4 * (m * N) ≤ 2 * edq d n L ρ x q + N * edq d n L ρ q (g ^ m * q) := by
    intro N
    have h1 := (hlow (m * N)).trans (hred (m * N))
    have h2 : edq d n L ρ q ((g ^ m) ^ N * q) ≤ N * edq d n L ρ q (g ^ m * q) := by
      induction N with
      | zero => simp [edq_self H hρ0]
      | succ N ih =>
        have t := edq_tri (n := n) (L := L) H hρ0 q ((g ^ m) ^ N * q) ((g ^ m) ^ (N + 1) * q)
        have e : edq d n L ρ ((g ^ m) ^ N * q) ((g ^ m) ^ (N + 1) * q) =
            edq d n L ρ q (g ^ m * q) := by
          rw [pow_succ, mul_assoc, edq_mul H hρ0]
        have ih' := ih ((hlow (m * N)).trans (hred (m * N)))
        push_cast
        linarith
    have t1 := edq_tri (n := n) (L := L) H hρ0 x q ((g ^ m) ^ N * x)
    have t2 := edq_tri (n := n) (L := L) H hρ0 q ((g ^ m) ^ N * q) ((g ^ m) ^ N * x)
    rw [edq_mul H hρ0, edq_symm H hρ0 q x] at t2
    rw [pow_mul] at h1
    push_cast at h1
    linarith
  obtain ⟨k', hk', e⟩ := hpow k k.2 m
  have hfin : L / 4 * m ≤ edq d n L ρ q (g ^ m * q) := by
    by_contra hcon
    push Not at hcon
    obtain ⟨N, hN⟩ := exists_nat_gt (2 * edq d n L ρ x q / (L / 4 * m - edq d n L ρ q (g ^ m * q)))
    rw [div_lt_iff₀ (by linarith)] at hN
    linarith [hq N]
  rw [hg, e, mul_assoc, edq_rel_right H hρ0 hk'] at hfin
  exact hfin

end Min

end EStageFull

end MathlibExt.GroupTheory.InfiniteBurnsideTwoPowerExponent
