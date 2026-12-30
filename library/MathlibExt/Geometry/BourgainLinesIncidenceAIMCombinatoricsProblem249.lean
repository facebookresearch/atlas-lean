/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared
import MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Bourgain's incidence bound for lines in three dimensions

`bourgainLinesIncidenceCubeBound_holds` proves the Guth–Katz bound with constant `1 / 24³`.
If a finite set meets each of `n²` distinct lines in `ℝ³` in at least `n` points and no plane
contains more than `n` of the lines, the set has at least `n³ / 24³` points.

If the set were smaller, we could retain a nonempty family in which every line has at least
`2n / 3` points shared by three or more lines. A low-degree polynomial vanishing on those points
vanishes on the retained lines. At regular points where three lines meet, its Hessian vanishes
on the tangent plane. A univariate Wronskian then forces too many lines into one plane.


## Attribution
Source: AIM workshop Recent trends in additive combinatorics (2004), problem list collected by E.
Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 3.12 (J.
Bourgain). UnsolvedMath record UM-20001124 (`AIM-COMBINATORICS-0249`), dataset
ulamai/UnsolvedMath
v1.8.0, CC BY 4.0.
-/

@[expose] public section

namespace MathlibExt.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249Wanted

open MathlibExt.Geometry.LinesInEuclideanThreeSpaceShared

/-- An affine subspace of `ℝ³` is a plane when its direction has dimension `2`. -/
def IsPlane (P : AffineSubspace ℝ E3) : Prop :=
  Module.finrank ℝ P.direction = 2

/-- Bourgain's incidence question (AIM, Recent trends in additive combinatorics, Problem 3.12) with
the Guth-Katz answer: there is `c > 0` such that whenever `L` is a set of `n²` lines in `ℝ³`
(`IsLine` of the shared module) with at most `n` of them in any plane and `S` is a finite set of
points meeting every line of `L` in at least `n` points, `|S| ≥ c n³`. -/
def bourgainLinesIncidenceCubeBound : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ (n : ℕ) (L : Finset (AffineSubspace ℝ E3)) (S : Finset E3),
    L.card = n ^ 2 → (∀ l ∈ L, IsLine l) →
    (∀ P : AffineSubspace ℝ E3, IsPlane P → {l | l ∈ L ∧ l ≤ P}.ncard ≤ n) →
    (∀ l ∈ L, n ≤ {x | x ∈ S ∧ x ∈ l}.ncard) →
    c * (n : ℝ) ^ 3 ≤ S.card

open MathlibExt.Geometry.JointsThreeHalvesAIMCombinatoricsProblem250Wanted
open MvPolynomial
noncomputable section

private abbrev Flat := AffineSubspace ℝ E3
private abbrev Poly := MvPolynomial (Fin 3) ℝ

private def along (P : Poly) (a v : E3) := lineRestrict P a v

private lemma along_eval (P : Poly) (a v : E3) (t : ℝ) :
    (along P a v).eval t = ev (a + t • v) P := by
  rw [along, eval_lineRestrict]
  rfl

private lemma along_degree (P : Poly) (a v : E3) :
    (along P a v).natDegree ≤ P.totalDegree :=
  natDegree_lineRestrict_le P a v

private def diff (P : Poly) (x : E3) : E3 →ₗ[ℝ] ℝ where
  toFun w := ∑ i, w i * ev x (pderiv i P)
  map_add' u v := by simp [add_mul, Finset.sum_add_distrib]
  map_smul' c v := by simp [Finset.mul_sum, mul_assoc]

private lemma along_deriv (P : Poly) (a v : E3) (t : ℝ) :
    (Polynomial.derivative (along P a v)).eval t = diff P (a + t • v) v := by
  have shift : along P (a + t • v) v =
      (along P a v).comp (Polynomial.X + Polynomial.C t) := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun s _ => ?_
    simp only [Set.mem_ofPred_eq, Polynomial.eval_comp, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_C, along_eval, add_smul]
    rw [add_comm (s • v), add_assoc]
  have h := deriv_lineRestrict P (a + t • v) v
  change (Polynomial.derivative (along P (a + t • v) v)).eval 0 = diff P (a + t • v) v at h
  simpa [shift, Polynomial.derivative_comp, Polynomial.eval_comp] using h

private def hess (P : Poly) (x v : E3) : E3 →ₗ[ℝ] ℝ :=
  ∑ i, v i • diff (pderiv i P) x

private lemma hess_apply (P : Poly) (x v w : E3) :
    hess P x v w = ∑ i, v i * diff (pderiv i P) x w := by
  simp [hess, LinearMap.sum_apply]

private lemma symmetry (P : Poly) (x v w : E3) :
    hess P x v w = hess P x w v := by
  simp only [hess_apply, diff, LinearMap.coe_mk, AddHom.coe_mk, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [pderiv_comm, mul_left_comm]

private def slope (P : Poly) (a v w : E3) : Polynomial ℝ :=
  ∑ i, Polynomial.C (w i) * along (pderiv i P) a v

private lemma slope_eval (P : Poly) (a v w : E3) (t : ℝ) :
    (slope P a v w).eval t = diff P (a + t • v) w := by
  simp [slope, Polynomial.eval_finsetSum, along_eval, diff]

private lemma slope_deriv (P : Poly) (a v w : E3) (t : ℝ) :
    (Polynomial.derivative (slope P a v w)).eval t = hess P (a + t • v) v w := by
  rw [symmetry]
  simp [slope, Polynomial.eval_finsetSum, along_deriv, hess_apply]

private lemma slope_degree (P : Poly) (a v w : E3) :
    (slope P a v w).natDegree ≤ P.totalDegree := by
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro i _
  refine (Polynomial.natDegree_C_mul_le _ _).trans ((along_degree _ _ _).trans ?_)
  by_cases h : pderiv i P = 0
  · simp [h]
  exact (totalDegree_pderiv_lt i h).le

open Polynomial in
private lemma wronskian_zero {f g : Polynomial ℝ} (hf : f.eval 0 = 0) (hg : g.eval 0 ≠ 0)
    (h : derivative f * g - f * derivative g = 0) : f = 0 := by
  have hd (n : ℕ) : Polynomial.X ^ (n + 1) ∣ f := by
    induction n with
    | zero =>
      rw [pow_one, Polynomial.X_dvd_iff]
      simpa [Polynomial.coeff_zero_eq_eval_zero] using hf
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      rw [hq, derivative_mul, derivative_X_pow, Nat.add_sub_cancel] at h
      have hh : Polynomial.C (↑(n + 1) : ℝ) * q * g +
          Polynomial.X * (derivative q * g - q * derivative g) = 0 := by
        apply mul_left_cancel₀ (pow_ne_zero n (Polynomial.X_ne_zero (R := ℝ)))
        rw [mul_zero, ← h, pow_succ]
        ring
      have he := congrArg (Polynomial.eval (0 : ℝ)) hh
      simp [hg] at he
      rw [hq, pow_succ]
      apply mul_dvd_mul_left
      rw [Polynomial.X_dvd_iff, Polynomial.coeff_zero_eq_eval_zero]
      exact he.resolve_left (by positivity)
  by_contra hne
  have := Polynomial.natDegree_le_of_dvd (hd f.natDegree) hne
  rw [Polynomial.natDegree_X_pow] at this
  omega

private lemma line_vector {l : Flat} (hl : IsLine l) :
    ∃ v ∈ l.direction, v ≠ (0 : E3) := by
  obtain ⟨v, hv⟩ := Module.finrank_pos_iff_exists_ne_zero.mp
    (show 0 < Module.finrank ℝ l.direction from hl.symm ▸ Nat.zero_lt_one)
  exact ⟨v, v.property, fun e => hv (Subtype.ext e)⟩

private lemma scalar {l : Flat} (hl : IsLine l) {v : E3} (hv : v ∈ l.direction)
    (hn : v ≠ 0) {w : E3} (hw : w ∈ l.direction) : ∃ c : ℝ, c • v = w := by
  have hspan : Submodule.span ℝ {v} = l.direction :=
    Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hv))
      ((finrank_span_singleton hn).trans hl.symm)
  exact Submodule.mem_span_singleton.mp (hspan.symm ▸ hw)

private lemma on_line {l : Flat} {a v : E3} (ha : a ∈ l) (hv : v ∈ l.direction) (t : ℝ) :
    a + t • v ∈ l := by
  rw [add_comm]
  exact AffineSubspace.vadd_mem_of_mem_direction (l.direction.smul_mem t hv) ha

private lemma root_bound {l : Flat} (hl : IsLine l) {a v : E3} (ha : a ∈ l)
    (hv : v ∈ l.direction) (hn : v ≠ 0) {T : Finset E3} (f : Polynomial ℝ)
    (hf : f ≠ 0) (hT : ∀ x ∈ T, x ∈ l) (h : ∀ t : ℝ, a + t • v ∈ T → f.eval t = 0) :
    T.card ≤ f.natDegree := by
  classical
  have cover : T ⊆ f.roots.toFinset.image (fun t : ℝ => a + t • v) := by
    intro x hx
    obtain ⟨t, ht⟩ := scalar hl hv hn (AffineSubspace.vsub_mem_direction (hT x hx) ha)
    have he : a + t • v = x := by rw [ht, vsub_eq_sub, add_comm, sub_add_cancel]
    exact Finset.mem_image.mpr ⟨t, Multiset.mem_toFinset.mpr
      ((Polynomial.mem_roots hf).mpr (h t (he.symm ▸ hx))), he⟩
  exact (Finset.card_le_card cover).trans (Finset.card_image_le.trans
    ((Multiset.toFinset_card_le _).trans (Polynomial.card_roots' f)))

private lemma along_zero {P : Poly} {l : Flat} {a v : E3} (ha : a ∈ l)
    (hv : v ∈ l.direction) (h : ∀ y ∈ l, ev y P = 0) : along P a v = 0 := by
  apply Polynomial.eq_of_infinite_eval_eq
  refine Set.infinite_univ.mono fun t _ => ?_
  change (along P a v).eval t = Polynomial.eval t 0
  rw [along_eval, h _ (on_line ha hv t), Polynomial.eval_zero]

private lemma tangent {P : Poly} {l : Flat} {x v : E3} (hx : x ∈ l)
    (hv : v ∈ l.direction) (h : ∀ y ∈ l, ev y P = 0) :
    diff P x v = 0 ∧ hess P x v v = 0 := by
  have he (t : ℝ) : diff P (x + t • v) v = 0 := by
    rw [← along_deriv, along_zero hx hv h, map_zero, Polynomial.eval_zero]
  have hs : slope P x v v = 0 := by
    apply Polynomial.eq_of_infinite_eval_eq
    refine Set.infinite_univ.mono fun t _ => ?_
    change (slope P x v v).eval t = Polynomial.eval t 0
    rw [slope_eval, he, Polynomial.eval_zero]
  refine ⟨by simpa using he 0, ?_⟩
  simpa [hs] using (slope_deriv P x v v 0).symm

private lemma ker_dim {g : E3 →ₗ[ℝ] ℝ} {e : E3} (he : g e ≠ 0) :
    Module.finrank ℝ (LinearMap.ker g) = 2 := by
  have hr : LinearMap.range g = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro t
    exact ⟨(t / g e) • e, by simp [div_mul_cancel₀ _ he]⟩
  have h := g.finrank_range_add_finrank_ker
  rw [hr, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at h
  omega

private lemma separate {l m : Flat} (hl : IsLine l) (hm : IsLine m) (hne : l ≠ m)
    {x : E3} (hx : x ∈ l) (hy : x ∈ m) {v : E3} (hv : v ∈ l.direction)
    (hn : v ≠ 0) : v ∉ m.direction := by
  intro hw
  have eq : x + (1 : ℝ) • v = x := line_inter_subsingleton hl hm hne
    ⟨on_line hx hv 1, on_line hy hw 1⟩ ⟨hx, hy⟩
  exact hn (by simpa using eq)

-- Three directions on which the second derivative vanishes determine its restriction
-- to the whole tangent plane.
private lemma flat_at {P : Poly} {l m k : Flat} (hl : IsLine l) (hm : IsLine m)
    (hk : IsLine k) (hlm : l ≠ m) (hkl : k ≠ l) (hkm : k ≠ m)
    {x : E3} (hxl : x ∈ l) (hxm : x ∈ m) (hxk : x ∈ k)
    (pl : ∀ y ∈ l, ev y P = 0) (pm : ∀ y ∈ m, ev y P = 0)
    (pk : ∀ y ∈ k, ev y P = 0) {e : E3} (he : diff P x e ≠ 0)
    {v u : E3} (hv : v ∈ l.direction) (hu : diff P x u = 0) :
    hess P x v u = 0 := by
  have span : l.direction ⊔ m.direction = LinearMap.ker (diff P x) := by
    have le : l.direction ⊔ m.direction ≤ LinearMap.ker (diff P x) :=
      sup_le (fun _ h => (tangent hxl h pl).1) (fun _ h => (tangent hxm h pm).1)
    obtain ⟨b, hb, hb0⟩ := line_vector hm
    have lt : l.direction < l.direction ⊔ m.direction :=
      lt_of_le_not_ge le_sup_left fun h =>
        separate hm hl hlm.symm hxm hxl hb hb0 (le_trans le_sup_right h hb)
    apply Submodule.eq_of_le_of_finrank_eq le
    have lo := Submodule.finrank_lt_finrank_of_lt lt
    have hi := Submodule.finrank_mono le
    rw [hl] at lo
    rw [ker_dim he] at hi ⊢
    omega
  obtain ⟨z, hz, hz0⟩ := line_vector hk
  have hsplit (w : E3) (hw : diff P x w = 0) :
      ∃ a ∈ l.direction, ∃ b ∈ m.direction, a + b = w :=
    Submodule.mem_sup.mp (by rw [span, LinearMap.mem_ker]; exact hw)
  obtain ⟨a, ha, b, hb, hab⟩ := hsplit z (tangent hxk hz pk).1
  have ha0 : a ≠ 0 := by
    intro h
    exact separate hk hm hkm hxk hxm hz hz0 (hab ▸ (by simpa [h] using hb : a + b ∈ m.direction))
  have hb0 : b ≠ 0 := by
    intro h
    exact separate hk hl hkl hxk hxl hz hz0 (hab ▸ (by simpa [h] using ha : a + b ∈ l.direction))
  have haa := (tangent hxl ha pl).2
  have hbb := (tangent hxm hb pm).2
  have hzz := (tangent hxk hz pk).2
  rw [← hab, map_add, symmetry P x (a + b) a, symmetry P x (a + b) b,
    map_add, map_add, symmetry P x b a, haa, hbb] at hzz
  have hab' : hess P x a b = 0 := by linarith
  obtain ⟨c, rfl⟩ := scalar hl ha ha0 hv
  obtain ⟨s, hs, t, ht, rfl⟩ := hsplit u hu
  obtain ⟨i, rfl⟩ := scalar hl ha ha0 hs
  obtain ⟨j, rfl⟩ := scalar hm hb hb0 ht
  rw [symmetry, map_smul, symmetry]
  simp [haa, hab']

open scoped Classical in
private def through (L : Finset Flat) (x : E3) := L.filter (x ∈ ·)

open scoped Classical in
private def hits (S : Finset E3) (l : Flat) := S.filter (· ∈ l)

open scoped Classical in
private lemma mem_through {L : Finset Flat} {x : E3} {l : Flat} :
    l ∈ through L x ↔ l ∈ L ∧ x ∈ l := Finset.mem_filter

open scoped Classical in
private lemma mem_hits {S : Finset E3} {x : E3} {l : Flat} :
    x ∈ hits S l ↔ x ∈ S ∧ x ∈ l := Finset.mem_filter

private def rich (S : Finset E3) (L : Finset Flat) (l : Flat) :=
  (hits S l).filter fun x => 2 < (through L x).card

-- Cap each multiplicity at two so that removing a line costs one unit
-- exactly at its points that lie on fewer than three lines.
private def cost (S : Finset E3) (L : Finset Flat) :=
  ∑ x ∈ S, min 2 (through L x).card

open scoped Classical in
private lemma through_erase (L : Finset Flat) (l : Flat) (x : E3) :
    through (L.erase l) x = (through L x).erase l := by
  ext m
  simp [mem_through, and_assoc]

open scoped Classical in
private lemma cost_erase (S : Finset E3) {L : Finset Flat} {l : Flat} (hl : l ∈ L) :
    cost S (L.erase l) + (hits S l).card = cost S L + (rich S L l).card := by
  classical
  unfold rich cost hits
  rw [Finset.filter_filter, Finset.card_filter, Finset.card_filter,
    ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [through_erase]
  by_cases h : x ∈ l
  · have hm := mem_through.mpr (And.intro hl h)
    have hp := Finset.card_pos.mpr ⟨l, hm⟩
    rw [Finset.card_erase_of_mem hm]
    simp only [h, ↓reduceIte, true_and]
    split <;> omega
  · rw [Finset.erase_eq_of_notMem (by simp [mem_through, h])]
    simp [h]

private lemma prune {S : Finset E3} {L : Finset Flat} {n : ℕ}
    (h : 3 * cost S L < n * L.card) (hr : ∀ l ∈ L, n ≤ (hits S l).card) :
    ∃ M ⊆ L, M.Nonempty ∧ ∀ l ∈ M, 2 * n ≤ 3 * (rich S M l).card := by
  classical
  induction L using Finset.strongInductionOn with
  | _ L ih =>
    by_cases he : ∃ l ∈ L, 3 * cost S (L.erase l) < n * (L.erase l).card
    · obtain ⟨l, hl, hlt⟩ := he
      obtain ⟨M, hM, hm, hrich⟩ := ih _ (Finset.erase_ssubset hl) hlt
        (fun m hmem => hr m (Finset.mem_of_mem_erase hmem))
      exact ⟨M, hM.trans (Finset.erase_subset _ _), hm, hrich⟩
    have hp : L.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (by omega : 0 < n * L.card))
    refine ⟨L, Finset.Subset.refl _, hp, fun l hl => ?_⟩
    have hle := not_lt.mp fun lt => he ⟨l, hl, lt⟩
    have eq : n * (L.erase l).card + n = n * L.card := by
      rw [← Nat.mul_succ, Nat.succ_eq_add_one, Finset.card_erase_add_one hl]
    have := cost_erase S hl
    specialize hr l hl
    omega

-- Differentiate while every point of T is singular. Each step lowers the degree.
private lemma regular_poly {T : Finset E3} (hne : T.Nonempty) (P : Poly) (hp : P ≠ 0)
    (hv : ∀ y ∈ T, ev y P = 0) :
    ∃ Q : Poly, Q.totalDegree ≤ P.totalDegree ∧ (∀ y ∈ T, ev y Q = 0) ∧
      ∃ a ∈ T, ∃ e : E3, diff Q a e ≠ 0 := by
  classical
  by_cases h : ∃ a ∈ T, ∃ e : E3, diff P a e ≠ 0
  · exact ⟨P, le_rfl, hv, h⟩
  push Not at h
  have hd : ∃ i, pderiv i P ≠ 0 := by
    by_contra! hz
    have hc := totalDegree_eq_zero_iff_eq_C.mp (eq_C_of_pderiv_eq_zero hz)
    obtain ⟨y, hy⟩ := hne
    specialize hv y hy
    rw [ev, hc, eval_C] at hv
    exact hp (hc.trans (by rw [hv, map_zero]))
  obtain ⟨i, hi⟩ := hd
  have hz (y) (hy : y ∈ T) : ev y (pderiv i P) = 0 := by
    simpa [diff, PiLp.single_apply] using h y hy (EuclideanSpace.single i 1)
  obtain ⟨Q, hq, hQ⟩ := regular_poly hne _ hi hz
  exact ⟨Q, hq.trans (totalDegree_pderiv_lt i hi).le, hQ⟩
termination_by P.totalDegree
decreasing_by exact totalDegree_pderiv_lt i hi

open scoped Classical in
private lemma others {L : Finset Flat} {l : Flat} {x : E3} (hl : l ∈ L) (hx : x ∈ l)
    (hr : 2 < (through L x).card) : 1 < (through (L.erase l) x).card := by
  classical
  rw [through_erase, Finset.card_erase_of_mem (mem_through.mpr ⟨hl, hx⟩)]
  omega

private lemma parallel {P : Poly} {L : Finset Flat} (hL : ∀ m ∈ L, IsLine m)
    (hv : ∀ m ∈ L, ∀ x ∈ m, ev x P = 0) {l : Flat} (hl : l ∈ L) {x v e : E3}
    (hx : x ∈ l) (hd : v ∈ l.direction) (he : diff P x e ≠ 0)
    (hr : 2 < (through L x).card) (w : E3) :
    hess P x v w * diff P x e - diff P x w * hess P x v e = 0 := by
  classical
  obtain ⟨m, hm, k, hk, hmk⟩ := Finset.one_lt_card.mp (others hl hx hr)
  obtain ⟨hm, hxm⟩ := mem_through.mp hm
  obtain ⟨hk, hxk⟩ := mem_through.mp hk
  obtain ⟨hml, hm⟩ := Finset.mem_erase.mp hm
  obtain ⟨hkl, hk⟩ := Finset.mem_erase.mp hk
  have hu : diff P x (diff P x e • w - diff P x w • e) = 0 := by
    simp [mul_comm]
  have ht := flat_at (hL l hl) (hL m hm) (hL k hk) hml.symm hkl hmk.symm
    hx hxm hxk (hv l hl) (hv m hm) (hv k hk) he hd hu
  simpa [mul_comm] using ht

private lemma vanish_line {P : Poly} {l : Flat} (hl : IsLine l) {B : Finset E3}
    (hB : ∀ x ∈ B, x ∈ l) (hv : ∀ x ∈ B, ev x P = 0) (hd : P.totalDegree < B.card) :
    ∀ x ∈ l, ev x P = 0 := by
  intro x hx
  obtain ⟨v, hv', hn⟩ := line_vector hl
  have hz : along P x v = 0 := by
    by_contra h
    have bound := root_bound hl hx hv' hn _ h hB fun t ht => (along_eval P x v t).trans (hv _ ht)
    exact hd.not_ge (bound.trans (along_degree P x v))
  simpa [hz] using (along_eval P x v 0).symm

-- A direction tangent at one regular point stays tangent along the line.
private lemma transport {P : Poly} {L : Finset Flat} (hL : ∀ m ∈ L, IsLine m)
    (hv : ∀ m ∈ L, ∀ y ∈ m, ev y P = 0) {l : Flat} (hl : l ∈ L)
    {B : Finset E3} {e : E3}
    (hB : ∀ y ∈ B, y ∈ l ∧ 2 < (through L y).card ∧ diff P y e ≠ 0)
    (hd : 2 * P.totalDegree < B.card) {x a w : E3} (hx : x ∈ B) (ha : a ∈ l)
    (hw : diff P x w = 0) : diff P a w = 0 := by
  obtain ⟨hxl, _, he⟩ := hB x hx
  obtain ⟨v, hvl, hn⟩ := line_vector (hL l hl)
  let f := slope P x v w
  let g := slope P x v e
  have hz : Polynomial.derivative f * g - f * Polynomial.derivative g = 0 := by
    by_contra h
    have bound := root_bound (hL l hl) hxl hvl hn _ h (fun y hy => (hB y hy).1) (by
      intro t ht
      obtain ⟨hy, hr, hreg⟩ := hB _ ht
      rw [Polynomial.eval_sub, Polynomial.eval_mul, Polynomial.eval_mul]
      simp only [f, g, slope_eval, slope_deriv]
      exact parallel hL hv hl hy hvl hreg hr w)
    have hf : f.natDegree ≤ P.totalDegree := slope_degree _ _ _ _
    have hg : g.natDegree ≤ P.totalDegree := slope_degree _ _ _ _
    apply hd.not_ge
    refine bound.trans ((Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_))
    · refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_derivative_le f
      omega
    · refine Polynomial.natDegree_mul_le.trans ?_
      have := Polynomial.natDegree_derivative_le g
      omega
  have hf := wronskian_zero (f := f) (g := g) (by simpa [f, slope_eval] using hw)
    (by simpa [g, slope_eval] using he) hz
  obtain ⟨t, ht⟩ := scalar (hL l hl) hvl hn (AffineSubspace.vsub_mem_direction ha hxl)
  have eq : x + t • v = a := by rw [ht, vsub_eq_sub, add_comm, sub_add_cancel]
  change slope P x v w = 0 at hf
  simpa only [hf, Polynomial.eval_zero, eq] using (slope_eval P x v w t).symm

-- At least two other lines pass through each point of B. Distinct points give
-- disjoint families, all contained in the tangent plane at a.
private lemma plane_count {P : Poly} {L M : Finset Flat} (hM : M ⊆ L)
    (hL : ∀ m ∈ M, IsLine m) (hv : ∀ m ∈ M, ∀ y ∈ m, ev y P = 0)
    {l : Flat} (hl : l ∈ M) {a e : E3} (ha : a ∈ l) (he : diff P a e ≠ 0)
    {B : Finset E3} (hB : ∀ y ∈ B, y ∈ l ∧ 2 < (through M y).card ∧ diff P y e ≠ 0)
    (hd : 2 * P.totalDegree < B.card) {n : ℕ}
    (hplane : ∀ H : Flat, IsPlane H → {m | m ∈ L ∧ m ≤ H}.ncard ≤ n) :
    2 * B.card ≤ n := by
  classical
  let H := AffineSubspace.mk' a (LinearMap.ker (diff P a))
  have hH : IsPlane H := by
    have eq : H.direction = LinearMap.ker (diff P a) :=
      AffineSubspace.direction_mk' a (LinearMap.ker (diff P a))
    rw [IsPlane, eq]
    exact ker_dim he
  let F := through (M.erase l)
  have disj : (B : Set E3).PairwiseDisjoint F := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro m hmx hmy
    obtain ⟨hm, hxm⟩ := mem_through.mp hmx
    obtain ⟨hne, hm⟩ := Finset.mem_erase.mp hm
    exact hxy (line_inter_subsingleton (hL m hm) (hL l hl) hne
      ⟨hxm, (hB x hx).1⟩ ⟨(mem_through.mp hmy).2, (hB y hy).1⟩)
  have sub : (↑(B.biUnion F) : Set Flat) ⊆ {m | m ∈ L ∧ m ≤ H} := by
    intro m hm
    obtain ⟨x, hx, hxm⟩ := Finset.mem_biUnion.mp hm
    obtain ⟨hm', hxm⟩ := mem_through.mp hxm
    have hmM := Finset.mem_of_mem_erase hm'
    refine ⟨hM hmM, fun y hy => ?_⟩
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, ← vsub_add_vsub_cancel y x a, map_add]
    have h₁ := (tangent hxm (AffineSubspace.vsub_mem_direction hy hxm) (hv m hmM)).1
    have h₂ := (tangent ha (AffineSubspace.vsub_mem_direction (hB x hx).1 ha) (hv l hl)).1
    rw [transport hL hv hl hB hd hx ha h₁, h₂, add_zero]
  calc
    2 * B.card = ∑ _x ∈ B, 2 := by simp [mul_comm]
    _ ≤ ∑ x ∈ B, (F x).card := Finset.sum_le_sum fun x hx =>
      others hl (hB x hx).1 (hB x hx).2.1
    _ = (B.biUnion F).card := (Finset.card_biUnion disj).symm
    _ = (↑(B.biUnion F) : Set Flat).ncard := (Set.ncard_coe_finset _).symm
    _ ≤ {m | m ∈ L ∧ m ≤ H}.ncard :=
      Set.ncard_le_ncard sub (L.finite_toSet.subset fun _ h => h.1)
    _ ≤ n := hplane H hH

-- On a line containing a regular point, a fixed nonzero component of the
-- gradient can vanish at no more points than the degree of the polynomial.
private lemma many_regular {l : Flat} (hl : IsLine l) {P : Poly} {a e : E3}
    (ha : a ∈ l) (he : diff P a e ≠ 0) {R : Finset E3} (hR : ∀ x ∈ R, x ∈ l) :
    ∃ B ⊆ R, (∀ x ∈ B, diff P x e ≠ 0) ∧ R.card ≤ B.card + P.totalDegree := by
  classical
  obtain ⟨v, hv, hn⟩ := line_vector hl
  have hne : slope P a v e ≠ 0 := by
    intro hz
    exact he (by simpa [hz] using (slope_eval P a v e 0).symm)
  let p := fun x => diff P x e ≠ 0
  refine ⟨R.filter p, Finset.filter_subset _ _, fun x hx => (Finset.mem_filter.mp hx).2, ?_⟩
  have hbad : (R.filter (fun x => ¬p x)).card ≤ P.totalDegree := by
    refine (root_bound hl ha hv hn _ hne (fun x hx => hR x (Finset.mem_filter.mp hx).1)
      ?_).trans (slope_degree _ _ _ _)
    intro t ht
    rw [slope_eval]
    exact not_not.mp (Finset.mem_filter.mp ht).2
  have := Finset.card_filter_add_card_filter_not (s := R) p
  omega

private lemma mem_rich {S : Finset E3} {M : Finset Flat} {l : Flat} {x : E3}
    (hx : x ∈ rich S M l) : x ∈ S ∧ x ∈ l ∧ 2 < (through M x).card := by
  obtain ⟨hx, hr⟩ := Finset.mem_filter.mp hx
  exact ⟨(mem_hits.mp hx).1, (mem_hits.mp hx).2, hr⟩

private lemma degree_bound {n : ℕ} (hn : 0 < n) {S : Finset E3} {L M : Finset Flat}
    (hM : M ⊆ L) (hm : M.Nonempty) (hL : ∀ l ∈ M, IsLine l)
    (hr : ∀ l ∈ M, 2 * n ≤ 3 * (rich S M l).card)
    (hplane : ∀ H : Flat, IsPlane H → {m | m ∈ L ∧ m ≤ H}.ncard ≤ n)
    {P : Poly} (hp : P ≠ 0) (hv : ∀ x ∈ S, ev x P = 0) :
    n < 8 * P.totalDegree := by
  classical
  by_contra! hsmall
  let T := S.filter fun x => 2 < (through M x).card
  have sub (l : Flat) : rich S M l ⊆ T := fun x hx =>
    Finset.mem_filter.mpr ⟨(mem_rich hx).1, (mem_rich hx).2.2⟩
  have ht : T.Nonempty := by
    obtain ⟨l, hl⟩ := hm
    have := hr l hl
    exact (Finset.card_pos.mp (by omega : 0 < (rich S M l).card)).mono (sub l)
  obtain ⟨Q, hq, hz, a, ha, e, he⟩ := regular_poly ht P hp
    (fun x hx => hv x (Finset.mem_filter.mp hx).1)
  have hvan (l) (hl : l ∈ M) : ∀ x ∈ l, ev x Q = 0 := by
    have := hr l hl
    exact vanish_line (hL l hl) (B := rich S M l) (fun _ hx => (mem_rich hx).2.1)
      (fun x hx => hz x (sub l hx)) (by omega)
  have ha' : 2 < (through M a).card := (Finset.mem_filter.mp ha).2
  obtain ⟨l, hl⟩ := Finset.card_pos.mp (by omega : 0 < (through M a).card)
  obtain ⟨hl, hal⟩ := mem_through.mp hl
  obtain ⟨B, hB, hreg, hsize⟩ := many_regular (hL l hl) hal he (R := rich S M l)
    (fun _ hx => (mem_rich hx).2.1)
  have hgood (x) (hx : x ∈ B) : x ∈ l ∧ 2 < (through M x).card ∧ diff Q x e ≠ 0 :=
    ⟨(mem_rich (hB hx)).2.1, (mem_rich (hB hx)).2.2, hreg x hx⟩
  have hrich := hr l hl
  have := plane_count hM hL hvan hl hal he hgood (by omega) hplane
  omega

end

/--
Resolved true with the sharp bound `|S| ≫ n³`: Guth and Katz proved Bourgain's conjecture (their
Theorem 1.2, posed at AIM in 2004): if `L` is a set of `n²` lines in `ℝ³` with at most `n` lines of
`L` in any plane and every line of `L` contains at least `n` points of `S`, then `|S| = Ω(n³)`.
Source: AIM workshop Recent trends in additive combinatorics (2004), problem list collected by E.
Croot and V. F. Lev, https://aimath.org/WWN/additivecomb/additivecomb.pdf, Problem 3.12 (J.
Bourgain); resolution: L. Guth and N. H. Katz, Algebraic methods in discrete analogs of the Kakeya
problem, Adv. Math. 225 (2010), 2828-2839, arXiv:0812.1043, Theorem 1.2 ('At AIM in 2004, Bourgain
conjectured the following'): L a set of N² lines in ℝ³, P a set of points, no more than N lines of L
in the same plane, each line of L containing at least N points of P; then |P| = Ω(N³),
https://doi.org/10.1016/j.aim.2010.05.015.
-/
public theorem bourgainLinesIncidenceCubeBound_holds : bourgainLinesIncidenceCubeBound
    := by
  classical
  refine ⟨1 / 13824, by norm_num, ?_⟩
  intro n L S hcard hL hplane hS
  by_contra! hsmall
  have hnat : 13824 * S.card < n ^ 3 := by
    have : (13824 : ℝ) * S.card < (n : ℝ) ^ 3 := by linarith
    exact_mod_cast this
  have hn : 0 < n := Nat.pos_of_ne_zero fun h => by simp [h] at hnat
  have hcost : cost S L ≤ 2 * S.card := by
    calc
      _ ≤ ∑ _x ∈ S, 2 := Finset.sum_le_sum fun _ _ => min_le_left _ _
      _ = _ := by simp [mul_comm]
  have hprune : 3 * cost S L < n * L.card := by
    rw [hcard, ← pow_succ']
    change 3 * cost S L < n ^ 3
    omega
  have hits_le (l) (hl : l ∈ L) : n ≤ (hits S l).card := by
    have eq : {x | x ∈ S ∧ x ∈ l} = (↑(hits S l) : Set E3) := by
      ext x
      exact mem_hits.symm
    rw [← Set.ncard_coe_finset, ← eq]
    exact hS l hl
  obtain ⟨M, hM, hm, hr⟩ := prune hprune hits_le
  have hsize : S.card < (n / 24 + 1) ^ 3 := by
    have h := Nat.pow_le_pow_left (by omega : n ≤ 24 * (n / 24 + 1)) 3
    rw [mul_pow] at h
    omega
  obtain ⟨P, hp, hd, hv⟩ := exists_vanishing S (n / 24) hsize
  have := degree_bound hn hM hm (fun l hl => hL l (hM hl)) hr hplane hp hv
  omega

end MathlibExt.Geometry.BourgainLinesIncidenceAIMCombinatoricsProblem249Wanted
