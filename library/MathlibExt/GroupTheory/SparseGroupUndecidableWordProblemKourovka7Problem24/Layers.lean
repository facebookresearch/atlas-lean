/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Defs
import MathlibExt.GroupTheory.SparseGroupUndecidableWordProblemKourovka7Problem24.Monomials
import Mathlib.GroupTheory.Abelianization.Defs
import Mathlib.GroupTheory.QuotientGroup.Basic
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.SetTheory.Cardinal.Free
import Mathlib.Tactic.Group

/-!
# Laws in groups with central second derived subgroup

We compare a chain of fully invariant subgroups of `F`, using `D = F'` and `Z = F''`.
Modulo `D`, projecting to one letter reduces the problem to a cyclic group. In `D/Z`,
conjugating a generator commutator gives a monomial whose exponents record the conjugator
in the abelianization. In `Z`, the brackets of two such commutators only need one shift,
since simultaneous conjugation fixes each bracket modulo the laws.

For this last layer, test every substitution and every translate of a sum of brackets.
These tests are closed under renaming and shifting even when the renaming is not onto.
Adding a reflected sum recovers ordinary membership by `average` and `central_stable`.
-/

namespace SparseLayers

open MathlibExt.GroupTheory.NilpotentClassFourVarietyLatticeKourovka3Problem53Wanted
  (IsFullyInvariant)
open scoped commutatorElement

noncomputable section

local notation "F" => FreeGroup ℕ
local notation "D" => commutator (FreeGroup ℕ)
local notation "Z" => ⁅commutator (FreeGroup ℕ), commutator (FreeGroup ℕ)⁆
local notation "E" => ℕ →₀ ℕ
local notation "T" => (ℕ × ℕ × ℕ × ℕ) × (ℕ →₀ ℕ) × (ℕ →₀ ℕ)

private def c (i j : ℕ) : F := ⁅FreeGroup.of i, FreeGroup.of j⁆

private def act (w x : F) : F := MulAut.conj w x

private lemma memD (x y : F) : ⁅x, y⁆ ∈ D :=
  Subgroup.commutator_mem_commutator (Subgroup.mem_top x) (Subgroup.mem_top y)

private lemma cD (i j : ℕ) : c i j ∈ D := memD _ _

private lemma mapD (f : F →* F) {x : F} (hx : x ∈ D) : f x ∈ D := by
  have h := Subgroup.mem_map_of_mem f hx
  rw [map_commutator_eq] at h
  exact Subgroup.commutator_mono le_top le_top h

private lemma actD (w : F) {x : F} (hx : x ∈ D) : act w x ∈ D :=
  mapD (MulAut.conj w).toMonoidHom hx

private lemma mapZ (f : F →* F) {x : F} (hx : x ∈ Z) : f x ∈ Z := by
  have h := Subgroup.mem_map_of_mem f hx
  rw [Subgroup.map_commutator] at h
  have hf : (D).map f ≤ D := Subgroup.map_le_iff_le_comap.mpr fun _ => mapD f
  exact Subgroup.commutator_mono hf hf h

private lemma normal {V : Subgroup F} (h : IsFullyInvariant V) : V.Normal :=
  ⟨fun _ hx g => h (MulAut.conj g).toMonoidHom (Subgroup.mem_map_of_mem _ hx)⟩

private lemma d_induction {P : F → Prop} (one : P 1)
    (gen : ∀ w i j, P (act w (c i j)))
    (mul : ∀ x ∈ D, ∀ y ∈ D, P x → P y → P (x * y)) : ∀ x ∈ D, P x := by
  let S : Set F := {x | ∃ i j, c i j = x}
  let K := Subgroup.normalClosure S
  let π := QuotientGroup.mk' K
  have all (x : F) (hs : ∀ i, Commute (π x) (π (FreeGroup.of i))) :
      ∀ y, Commute (π x) (π y) := by
    intro y
    induction y using FreeGroup.induction_on with
    | one => simp
    | of i => exact hs i
    | inv_of i ih => rw [map_inv]; exact ih.inv_right
    | mul a b ha hb => rw [map_mul]; exact ha.mul_right hb
  have hd : D ≤ K := by
    apply Subgroup.commutator_le.mpr
    intro x _ y _
    apply (QuotientGroup.eq_one_iff (N := K) _).mp
    change π ⁅x, y⁆ = 1
    rw [map_commutatorElement, commutatorElement_eq_one_iff_commute]
    apply all x _ y
    intro i
    apply Commute.symm
    apply all _ _ x
    intro j
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff (N := K) _).mpr
      (Subgroup.subset_normalClosure (show c i j ∈ S from ⟨i, j, rfl⟩))
  have hk : K ≤ D := Subgroup.normalClosure_le_normal (by
    rintro x ⟨i, j, rfl⟩
    exact memD _ _)
  intro x hx
  have h : x ∈ Subgroup.closure (Group.conjugatesOfSet S) := hd hx
  clear hx
  suffices P x ∧ P x⁻¹ from this.1
  induction h using Subgroup.closure_induction with
  | mem z hz =>
    obtain ⟨_, ⟨i, j, rfl⟩, e⟩ := Group.mem_conjugatesOfSet_iff.mp hz
    obtain ⟨w, rfl⟩ := isConj_iff.mp e
    refine ⟨gen w i j, ?_⟩
    change P ((MulAut.conj w) ⁅FreeGroup.of i, FreeGroup.of j⁆)⁻¹
    rw [← map_inv, commutatorElement_inv]
    exact gen w j i
  | one => exact ⟨one, by simpa⟩
  | inv a _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩
  | mul a b ha hb ia ib =>
    refine ⟨mul _ (hk ha) _ (hk hb) ia.1 ib.1, ?_⟩
    rw [mul_inv_rev]
    exact mul _ ((D).inv_mem (hk hb)) _ ((D).inv_mem (hk ha)) ib.2 ia.2

private def ab : F →* Group.Abelianization F := Group.Abelianization.of

private def positive (p : E) : Group.Abelianization F :=
  p.prod fun i n => ab (FreeGroup.of i) ^ n

private def word (p q : E) : F :=
  Function.surjInv (Group.Abelianization.surjective_of F) (positive p / positive q)

private lemma word_ab (p q : E) : ab (word p q) = positive p / positive q :=
  Function.rightInverse_surjInv (Group.Abelianization.surjective_of F) _

private lemma positive_add (p q : E) : positive (p + q) = positive p * positive q := by
  exact Finsupp.prod_add_index (fun _ _ => pow_zero _) (fun _ _ _ _ => pow_add _ _ _)

private lemma word_exists (x : F) : ∃ p q, ab (word p q) = ab x := by
  simp only [word_ab]
  induction x using FreeGroup.induction_on with
  | one => exact ⟨0, 0, by simp⟩
  | of i =>
    refine ⟨Finsupp.single i 1, 0, ?_⟩
    simp [positive]
  | inv_of _ ih =>
    obtain ⟨p, q, h⟩ := ih
    exact ⟨q, p, by rw [map_inv, ← h, inv_div]⟩
  | mul x y hx hy =>
    obtain ⟨p, q, h⟩ := hx
    obtain ⟨u, v, h'⟩ := hy
    exact ⟨p + u, q + v, by rw [positive_add, positive_add, map_mul, ← h, ← h', div_mul_div_comm]⟩

private lemma word_move (f : ℕ ↪o ℕ) (p q u v : E) :
    ab (word (u.embDomain f.toEmbedding + p) (v.embDomain f.toEmbedding + q)) =
      ab (word p q * FreeGroup.map f (word u v)) := by
  let g := Group.Abelianization.map (FreeGroup.map f)
  have hm (x : F) : ab (FreeGroup.map f x) = g (ab x) := rfl
  have hp (a : E) : g (positive a) = positive (a.embDomain f.toEmbedding) := by
    unfold positive
    rw [Finsupp.prod_embDomain]
    simp [Finsupp.prod, g, ab]
  rw [word_ab, positive_add, positive_add, map_mul, word_ab, hm, word_ab, map_div, hp, hp,
    div_mul_div_comm, mul_comm _ (positive p), mul_comm _ (positive q)]

private def move (f : ℕ ↪o ℕ) (p q : E) (t : T) : T :=
  ((f t.1.1, f t.1.2.1, f t.1.2.2.1, f t.1.2.2.2),
    t.2.1.embDomain f.toEmbedding + p, t.2.2.embDomain f.toEmbedding + q)

private def mid (t : T) : F := act (word t.2.1 t.2.2) (c t.1.1 t.1.2.1)

private def bracket (σ : F →* F) (r : F) (t : T) : F :=
  ⁅σ (c t.1.1 t.1.2.1), act (r * σ (word t.2.1 t.2.2)) (σ (c t.1.2.2.1 t.1.2.2.2))⁆

private def reflect (t : T) : T :=
  ((t.1.2.2.2, t.1.2.2.1, t.1.1, t.1.2.1), t.2.2, t.2.1)

private def subst (w : F) : F →* F :=
  FreeGroup.lift fun i => ⁅w, FreeGroup.of i⁆⁻¹ * FreeGroup.of i

variable {H : Type} [Group H] (q : F →* H)

private def Metabelian : Prop := ∀ x ∈ D, ∀ y ∈ D, Commute (q x) (q y)

private lemma act_congr (h : Metabelian q) {a b x : F} (he : ab a = ab b) (hx : x ∈ D) :
    q (act a x) = q (act b x) := by
  have hd : b⁻¹ * a ∈ D := by
    rw [← Group.Abelianization.ker_of]
    change ab (b⁻¹ * a) = 1
    rw [map_mul, map_inv, he, inv_mul_cancel]
  have hc := (h _ hd x hx).eq
  rw [map_mul, map_inv] at hc
  simp only [act, MulAut.conj_apply, map_mul, map_inv]
  calc
    _ = q b * (q b⁻¹ * q a * q x) * (q a)⁻¹ := by rw [map_inv]; group
    _ = _ := by rw [map_inv, hc]; group

private lemma act_mul (a b x : F) : act (a * b) x = act a (act b x) := by
  simp only [act, MulAut.conj_apply]
  group

private lemma map_act (σ : F →* F) (a x : F) : σ (act a x) = act (σ a) (σ x) := by
  simp only [act, MulAut.conj_apply, map_mul, map_inv]

private lemma mid_move (h : Metabelian q) (f : ℕ ↪o ℕ) (p s : E) (t : T) :
    q (mid (move f p s t)) = q (act (word p s) (FreeGroup.map f (mid t))) := by
  simp only [mid, move, c, map_act, map_commutatorElement, FreeGroup.map.of, ← act_mul]
  exact act_congr q h (word_move f p s _ _) (memD _ _)

private lemma mid_repr (h : Metabelian q) (x : F) (hx : x ∈ D) :
    ∃ l : List T, q x = q (l.map mid).prod := by
  refine d_induction (P := fun a => ∃ l : List T, q a = q (l.map mid).prod)
    ⟨[], rfl⟩ ?_ ?_ x hx
  · intro w i j
    obtain ⟨p, s, hw⟩ := word_exists w
    refine ⟨[((i, j, 0, 0), p, s)], ?_⟩
    rw [List.map_singleton, List.prod_singleton]
    exact act_congr q h hw.symm (memD _ _)
  · rintro a _ b _ ⟨l, hl⟩ ⟨k, hk⟩
    exact ⟨l ++ k, by rw [List.map_append, List.prod_append, map_mul, map_mul, hl, hk]⟩

-- In a metabelian image, both crossed homomorphisms take values in the same abelian subgroup.
private lemma subst_formula (h : Metabelian q) (w x : F) :
    q (subst w x) = q (⁅w, x⁆⁻¹ * x) := by
  let g : F →* H := {
    toFun := fun a => q (⁅w, a⁆⁻¹ * a)
    map_one' := by simp [commutatorElement_def]
    map_mul' := by
      intro a b
      have e : ⁅w, a * b⁆ = ⁅w, a⁆ * act a ⁅w, b⁆ := by
        simp only [commutatorElement_mul_right_eq_mul_conj, act, MulAut.conj_apply, mul_assoc]
      have hc := (h _ (memD w a) _ (actD a (memD w b))).eq
      rw [e, map_mul q _ (a * b), map_inv, map_mul q ⁅w, a⁆, hc]
      simp only [act, MulAut.conj_apply, map_mul, map_inv]
      group }
  have hg : q.comp (subst w) = g := by
    apply FreeGroup.ext_hom
    intro i
    simp only [MonoidHom.comp_apply, subst, FreeGroup.lift_apply_of]
    rfl
  exact DFunLike.congr_fun hg x

private structure Laws : Prop where
  cube : ∀ x ∈ D, q x ^ 3 = 1
  central : ∀ x ∈ D, ∀ y ∈ D, q ⁅x, y⁆ ∈ Subgroup.center H

private def reduce : F →* H ⧸ Subgroup.center H :=
  (QuotientGroup.mk' (Subgroup.center H)).comp q

private lemma Laws.meta (h : Laws q) : Metabelian (reduce q) := by
  intro x hx y hy
  rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
  exact (QuotientGroup.eq_one_iff _).mpr (h.central x hx y hy)

private lemma bracket_congr {a b a' b' : F} (ha : reduce q a = reduce q a')
    (hb : reduce q b = reduce q b') : q ⁅a, b⁆ = q ⁅a', b'⁆ := by
  have ea : (q a)⁻¹ * q a' ∈ Subgroup.center H := QuotientGroup.eq.mp ha
  have eb : (q b)⁻¹ * q b' ∈ Subgroup.center H := QuotientGroup.eq.mp hb
  have h₁ : ⁅(q a)⁻¹ * q a', q b'⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp ea) _).symm
  have h₂ : ⁅q a, (q b)⁻¹ * q b'⁆ = 1 :=
    commutatorElement_eq_one_iff_mul_comm.mpr ((Subgroup.mem_center_iff.mp eb) _)
  rw [map_commutatorElement, map_commutatorElement]
  calc
    _ = ⁅q a, q b * ((q b)⁻¹ * q b')⁆ := by
      rw [commutatorElement_mul_right_eq_mul_conj, h₂, mul_one, mul_inv_cancel_right]
    _ = ⁅q a * ((q a)⁻¹ * q a'), q b'⁆ := by
      rw [mul_inv_cancel_left, commutatorElement_mul_left_eq_conj_mul,
        h₁, mul_one, mul_inv_cancel, one_mul]
    _ = _ := by rw [mul_inv_cancel_left]

private lemma central_act {z : F} (hz : q z ∈ Subgroup.center H) (w : F) :
    q (act w z) = q z := by
  rw [act, MulAut.conj_apply, map_mul, map_mul, map_inv, Subgroup.mem_center_iff.mp hz,
    mul_inv_cancel_right]

private lemma simultaneous (h : Laws q) {x y : F} (hx : x ∈ D) (hy : y ∈ D) (w : F) :
    q ⁅act w x, act w y⁆ = q ⁅x, y⁆ := by
  rw [act, act, ← map_commutatorElement]
  exact central_act q (h.central _ hx _ hy) w

private lemma bilinear (h : Laws q) {a b x : F} (ha : a ∈ D) (hb : b ∈ D) (hx : x ∈ D) :
    q ⁅a * b, x⁆ = q ⁅a, x⁆ * q ⁅b, x⁆ := by
  rw [commutatorElement_mul_left_eq_conj_mul, map_mul]
  change q (act a ⁅b, x⁆) * _ = _
  rw [central_act q (h.central _ hb _ hx), Subgroup.mem_center_iff.mp (h.central _ ha _ hx)]

private lemma bilinear_right (h : Laws q) {a b x : F} (hx : x ∈ D) (hb : b ∈ D) :
    q ⁅x, a * b⁆ = q ⁅x, a⁆ * q ⁅x, b⁆ := by
  rw [commutatorElement_mul_right_eq_mul_conj, mul_assoc ⁅x, a⁆, mul_assoc ⁅x, a⁆, map_mul]
  exact congrArg (_ * ·) (central_act q (h.central _ hx _ hb) a)

private lemma both_inv (h : Laws q) {x y : F} (hx : x ∈ D) (hy : y ∈ D) :
    q ⁅x⁻¹, y⁻¹⁆ = q ⁅x, y⁆ := by
  have he (a b : F) (ha : a ∈ D) (hb : b ∈ D) : q ⁅a⁻¹, b⁆ = (q ⁅a, b⁆)⁻¹ := by
    rw [commutatorElement_inv_left, ← map_inv, commutatorElement_inv]
    simpa only [act, MulAut.conj_apply, inv_inv] using central_act q (h.central b hb a ha) a⁻¹
  rw [he _ _ hx ((D).inv_mem hy), ← map_inv, commutatorElement_inv, he _ _ hy hx,
    ← map_inv, commutatorElement_inv]

private lemma transfer_inv (h : Laws q) {x : F} (hx : x ∈ D) (w : F) :
    reduce q (subst w x) = reduce q (x * act w x)⁻¹ := by
  rw [subst_formula _ (h.meta q)]
  have cube : reduce q x ^ 3 = 1 := by
    change QuotientGroup.mk' (Subgroup.center H) (q x) ^ 3 = 1
    rw [← map_pow, h.cube x hx, map_one]
  have sqr : reduce q x * reduce q x = (reduce q x)⁻¹ := by
    rw [eq_inv_iff_mul_eq_one, ← sq, ← pow_succ, cube]
  have e : ⁅w, x⁆ = act w x * x⁻¹ := rfl
  have hc := (h.meta q x hx _ (actD w hx)).inv_right
  rw [e, mul_inv_rev, inv_inv, map_mul, map_mul, map_inv, mul_inv_rev, map_mul, map_inv,
    map_inv, hc.eq, mul_assoc, sqr]

private lemma across (h : Laws q) {x y : F} (hx : x ∈ D) (hy : y ∈ D) (w : F) :
    q ⁅act w x, y⁆ = q ⁅x, act w⁻¹ y⁆ := by
  rw [← simultaneous q h hx (actD w⁻¹ hy) w, ← act_mul, mul_inv_cancel]
  simp [act]

-- On derived words modulo the center, the substitution acts by minus the sum of the
-- identity and conjugation by `w`. The two cross terms therefore give opposite shifts.
private lemma scalar_shift (h : Laws q) {x y : F} (hx : x ∈ D) (hy : y ∈ D) (w : F) :
    q (subst w ⁅x, y⁆) = q ⁅x, y⁆ ^ 2 * (q ⁅x, act w y⁆ * q ⁅x, act w⁻¹ y⁆) := by
  rw [map_commutatorElement, bracket_congr q (transfer_inv q h hx w) (transfer_inv q h hy w),
    both_inv q h ((D).mul_mem hx (actD w hx)) ((D).mul_mem hy (actD w hy)),
    bilinear q h hx (actD w hx) ((D).mul_mem hy (actD w hy)),
    bilinear_right q h hx (actD w hy), bilinear_right q h (actD w hx) (actD w hy),
    simultaneous q h hx hy, across q h hx hy, sq]
  have hc := Subgroup.mem_center_iff.mp (h.central x hx y hy)
  rw [← mul_assoc, mul_assoc (q ⁅x, y⁆), hc, mul_assoc]

private lemma through (σ : F →* F) {a b : F} (h : ab a = ab b) : ab (σ a) = ab (σ b) :=
  congrArg (Group.Abelianization.map σ) h

private lemma bracket_move (h : Laws q) (σ : F →* F) (r : F) (f : ℕ ↪o ℕ) (p s : E) (t : T) :
    q (bracket σ r (move f p s t)) =
      q (bracket (σ.comp (FreeGroup.map f)) (r * σ (word p s)) t) := by
  have hc (i j : ℕ) : FreeGroup.map f (c i j) = c (f i) (f j) := by
    rw [c, map_commutatorElement, FreeGroup.map.of, FreeGroup.map.of]; rfl
  simp only [bracket, move, MonoidHom.comp_apply, hc]
  apply bracket_congr q rfl
  apply act_congr _ (h.meta q) _ (mapD σ (memD _ _))
  rw [mul_assoc, ← map_mul, map_mul ab, map_mul ab r, through σ (word_move f p s _ _)]

private lemma bracket_reflect (h : Laws q) (σ : F →* F) (r : F) (t : T) :
    q (bracket σ r (reflect t)) = q (bracket σ r⁻¹ t) := by
  have hc (i j) : c j i = (c i j)⁻¹ := (commutatorElement_inv _ _).symm
  simp only [bracket, reflect]
  rw [hc t.1.2.2.1 t.1.2.2.2, map_inv, commutatorElement_inv_left]
  have hx := mapD σ (cD t.1.1 t.1.2.1)
  have hy := mapD σ (cD t.1.2.2.1 t.1.2.2.2)
  have e (a b w : F) (ha : a ∈ D) (hb : b ∈ D) :
      q (w⁻¹ * ⁅a, b⁆ * w) = q ⁅a, b⁆ := by
    simpa only [act, MulAut.conj_apply, inv_inv] using central_act q (h.central _ ha _ hb) w⁻¹
  rw [e _ _ _ (actD _ hx) hy, across q h hx hy]
  apply bracket_congr q rfl
  apply act_congr _ (h.meta q) _ hy
  have hw : ab (word t.2.2 t.2.1) = ab (word t.2.1 t.2.2)⁻¹ := by
    rw [map_inv, word_ab, word_ab, inv_div]
  rw [map_inv, map_mul, through σ hw, map_inv, map_inv, mul_inv_rev, inv_inv,
    mul_comm, map_mul, map_inv]

private lemma central_bracket (h : Laws q) (σ : F →* F) (r : F) (t : T) :
    q (bracket σ r t) ∈ Subgroup.center H :=
  h.central _ (mapD σ (memD _ _)) _ (actD _ (mapD σ (memD _ _)))

private lemma base_bracket (σ : F →* F) (t : T) :
    σ (bracket (.id F) 1 t) = bracket σ 1 t := by
  simp only [bracket, MonoidHom.id_apply, one_mul, map_commutatorElement, map_act]

private lemma pair (h : Laws q) (σ : F →* F) (r : F) (t : T) :
    q (bracket σ r t) * q (bracket σ r⁻¹ t) =
      q (subst r (bracket σ 1 t)) * q (bracket σ 1 t) := by
  let a := σ (c t.1.1 t.1.2.1)
  let b := act (σ (word t.2.1 t.2.2)) (σ (c t.1.2.2.1 t.1.2.2.2))
  have ha : a ∈ D := mapD σ (memD _ _)
  have hb : b ∈ D := actD _ (mapD σ (memD _ _))
  have hz : bracket σ 1 t = ⁅a, b⁆ := by rw [bracket, one_mul]
  have he (w : F) : bracket σ w t = ⁅a, act w b⁆ := by rw [bracket, act_mul]
  rw [hz, he, he, scalar_shift q h ha hb, mul_assoc,
    Subgroup.mem_center_iff.mp (h.central a ha b hb) (_ * _), ← mul_assoc, ← pow_succ,
    h.cube _ (memD _ _), one_mul]

-- Reflecting a term exchanges the two slots, inverts one commutator, and negates the shift.
-- Thus the sum with its reflection tests the two opposite translates together.
private lemma average (h : Laws q) (σ : F →* F) (r : F) (l : List T) :
    q ((l ++ l.map reflect).map (bracket σ r)).prod =
      q (subst r (σ (l.map (bracket (.id F) 1)).prod)) *
        q (σ (l.map (bracket (.id F) 1)).prod) := by
  have switch (s : List T) : q ((s.map reflect).map (bracket σ r)).prod =
      q (s.map (bracket σ r⁻¹)).prod := by
    simp only [map_list_prod, List.map_map, Function.comp_def, bracket_reflect q h]
  rw [List.map_append, List.prod_append, map_mul, switch]
  induction l with
  | nil => simp
  | cons t l ih =>
    simp only [List.map_cons, List.prod_cons, map_mul, base_bracket]
    have h₁ : Commute (q (l.map (bracket σ r)).prod) (q (bracket σ r⁻¹ t)) :=
      Subgroup.mem_center_iff.mp (central_bracket q h σ r⁻¹ t) _
    have h₂ : Commute (q (subst r (σ (l.map (bracket (.id F) 1)).prod))) (q (bracket σ 1 t)) :=
      Subgroup.mem_center_iff.mp (central_bracket q h σ 1 t) _
    rw [h₁.mul_mul_mul_comm, h₂.mul_mul_mul_comm, pair q h, ih]

private lemma central_repr (h : Laws q) (z : F) (hz : z ∈ Z) :
    ∃ l : List T, q z = q (l.map (bracket (.id F) 1)).prod := by
  let P (x : F) := ∃ l : List T, q x = q (l.map (bracket (.id F) 1)).prod
  have one : P 1 := ⟨[], rfl⟩
  have combine {a b x : F} (hx : q x = q a * q b) (ha : P a) (hb : P b) : P x := by
    obtain ⟨l, hl⟩ := ha
    obtain ⟨k, hk⟩ := hb
    exact ⟨l ++ k, by rw [List.map_append, List.prod_append, map_mul, hx, hl, hk]⟩
  have basic : ∀ a ∈ D, ∀ b ∈ D, P ⁅a, b⁆ := by
    refine d_induction (P := fun a => ∀ b ∈ D, P ⁅a, b⁆) ?_ ?_ ?_
    · intro b _
      simpa [commutatorElement_def] using one
    · intro w i j
      have ha : act w (c i j) ∈ D := actD w (memD _ _)
      refine d_induction (P := fun b => P ⁅act w (c i j), b⁆) ?_ ?_ ?_
      · simpa [commutatorElement_def] using one
      · intro v k l
        obtain ⟨p, s, hw⟩ := word_exists (w⁻¹ * v)
        refine ⟨[((i, j, k, l), p, s)], ?_⟩
        rw [List.map_singleton, List.prod_singleton, across q h (cD i j) (actD v (cD k l)),
          ← act_mul, bracket, MonoidHom.id_apply, MonoidHom.id_apply, MonoidHom.id_apply, one_mul]
        exact bracket_congr q rfl (act_congr _ (h.meta q) hw.symm (memD _ _))
      · intro b _ d hd hb hd'
        exact combine (bilinear_right q h ha hd) hb hd'
    · intro a ha b hb ia ib x hx
      exact combine (bilinear q h ha hb hx) (ia _ hx) (ib _ hx)
  suffices P z ∧ P z⁻¹ from this.1
  rw [Subgroup.commutator_def] at hz
  induction hz using Subgroup.closure_induction with
  | mem x hx =>
    obtain ⟨a, ha, b, hb, rfl⟩ := hx
    rw [commutatorElement_inv]
    exact ⟨basic _ ha _ hb, basic _ hb _ ha⟩
  | one => exact ⟨one, by rwa [inv_one]⟩
  | inv a _ ih => exact ⟨ih.2, by rw [inv_inv]; exact ih.1⟩
  | mul a b _ _ ia ib =>
    rw [mul_inv_rev]
    exact ⟨combine (map_mul _ _ _) ia.1 ib.1, combine (map_mul _ _ _) ib.2 ia.2⟩

variable (V : ℕ → Subgroup F) (hm : Monotone V) (hi : ∀ n, IsFullyInvariant (V n))

private lemma test_iff {W : Subgroup F} [W.Normal] (e : T → F) (l : List T) :
    (l.map (fun t => QuotientGroup.mk' W (e t))).prod = 1 ↔ (l.map e).prod ∈ W := by
  rw [← QuotientGroup.eq_one_iff]
  change _ ↔ QuotientGroup.mk' W (l.map e).prod = 1
  rw [map_list_prod, List.map_map]; rfl

include hm in
private lemma stable_tests [∀ n, (V n).Normal] {ι : Type} (e : ι → T → F)
    (hc : ∀ n i a b, Commute (QuotientGroup.mk' (V n) (e i a))
      (QuotientGroup.mk' (V n) (e i b)))
    (he : ∀ n i a, QuotientGroup.mk' (V n) (e i a) ^ 3 = 1)
    (hs : ∀ n (l : List T), (∀ i, (l.map (e i)).prod ∈ V n) →
      ∀ (f : ℕ ↪o ℕ) (p s : E) i, (l.map (fun t => e i (move f p s t))).prod ∈ V n) :
    ∃ n, ∀ m ≥ n, ∀ l : List T, (∀ i, (l.map (e i)).prod ∈ V m) →
      ∀ i, (l.map (e i)).prod ∈ V n := by
  have hv := EquivariantMonomials.stabilize
    (fun n i t => QuotientGroup.mk' (V n) (e i t)) hc he
    (fun n m h l hl i => (test_iff (e i) l).mpr (hm h ((test_iff (e i) l).mp (hl i))))
    (fun n l hl f p s i => (test_iff (fun t => e i (move f p s t)) l).mpr
      (hs n l (fun j => (test_iff (e j) l).mp (hl j)) f p s i))
  obtain ⟨n, hn⟩ := hv
  exact ⟨n, fun m h l hl i => (test_iff (e i) l).mp
    (hn m h l (fun j => (test_iff (e j) l).mpr (hl j)) i)⟩

include hm in
private lemma transfer [∀ n, (V n).Normal] {x y : F}
    (he : QuotientGroup.mk' (V 0) x = QuotientGroup.mk' (V 0) y) (n : ℕ) : x ∈ V n ↔ y ∈ V n := by
  have h : x⁻¹ * y ∈ V n := hm (Nat.zero_le n) (QuotientGroup.eq.mp he)
  constructor
  · intro hx
    simpa using (V n).mul_mem hx h
  · intro hy
    simpa [mul_assoc] using (V n).mul_mem hy ((V n).inv_mem h)

include hm hi in
private lemma central_stable [∀ n, (V n).Normal]
    (h : ∀ n, Laws (QuotientGroup.mk' (V n))) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ Z, x ∈ V m → x ∈ V n := by
  let e (i : (F →* F) × F) := bracket i.1 i.2
  let π n := QuotientGroup.mk' (V n)
  have hs (n) (l : List T) (hl : ∀ i, (l.map (e i)).prod ∈ V n)
      (f : ℕ ↪o ℕ) (p s : E) (i) : (l.map (fun t => e i (move f p s t))).prod ∈ V n := by
    obtain ⟨σ, r⟩ := i
    apply (test_iff _ _).mp
    simp only [e, bracket_move _ (h n)]
    exact (test_iff _ _).mpr (hl (σ.comp (FreeGroup.map f), r * σ (word p s)))
  obtain ⟨n, hn⟩ := stable_tests V hm e
    (fun n i a b => Subgroup.mem_center_iff.mp (central_bracket _ (h n) i.1 i.2 b) _)
    (fun n _ _ => (h n).cube _ (memD _ _)) hs
  refine ⟨n, fun m hnm x hx hxm => ?_⟩
  obtain ⟨l, hl⟩ := central_repr _ (h 0) x hx
  let z := (l.map (bracket (.id F) 1)).prod
  have hz : z ∈ V m := (transfer V hm hl m).mp hxm
  have ht (i) : ((l ++ l.map reflect).map (e i)).prod ∈ V m := by
    obtain ⟨σ, r⟩ := i
    change ((l ++ l.map reflect).map (bracket σ r)).prod ∈ V m
    apply (QuotientGroup.eq_one_iff _).mp
    change π m _ = 1
    rw [average _ (h m)]
    have ha : σ z ∈ V m := hi m σ (Subgroup.mem_map_of_mem _ hz)
    have hb : subst r (σ z) ∈ V m := hi m _ (Subgroup.mem_map_of_mem _ ha)
    have e₁ : π m (subst r (σ z)) = 1 := (QuotientGroup.eq_one_iff _).mpr hb
    have e₂ : π m (σ z) = 1 := (QuotientGroup.eq_one_iff _).mpr ha
    change π m (subst r (σ z)) * π m (σ z) = 1
    rw [e₁, e₂, one_mul]
  have hn' := (QuotientGroup.eq_one_iff _).mpr (hn m hnm _ ht (.id F, 1))
  change π n ((l ++ l.map reflect).map (bracket (.id F) 1)).prod = 1 at hn'
  have hsub : subst 1 = .id F := by
    apply FreeGroup.ext_hom
    intro i
    simp [subst, commutatorElement_def]
  rw [average _ (h n), hsub, MonoidHom.id_apply, MonoidHom.id_apply] at hn'
  have hd : z ∈ D := by
    apply Subgroup.list_prod_mem
    intro a ha
    obtain ⟨t, _, rfl⟩ := List.mem_map.mp ha
    exact memD _ _
  have h3 := (h n).cube _ hd
  rw [pow_succ, sq, hn', one_mul] at h3
  exact (transfer V hm hl n).mpr ((QuotientGroup.eq_one_iff _).mp h3)

include hm hi in
private lemma middle_stable [∀ n, (V n).Normal]
    (h : ∀ n, Laws (QuotientGroup.mk' (V n))) (hz : ∀ n, Z ≤ V n) :
    ∃ n, ∀ m ≥ n, ∀ x ∈ D, x ∈ V m → x ∈ V n := by
  have ha (n) : Metabelian (QuotientGroup.mk' (V n)) := by
    intro a ha b hb
    rw [← commutatorElement_eq_one_iff_commute, ← map_commutatorElement]
    exact (QuotientGroup.eq_one_iff _).mpr (hz n (Subgroup.commutator_mem_commutator ha hb))
  have hd (t) : mid t ∈ D := actD _ (cD _ _)
  have hs (n) (l : List T) (hl : ∀ _ : Unit, (l.map mid).prod ∈ V n)
      (f : ℕ ↪o ℕ) (p s : E) (_ : Unit) : (l.map (fun t => mid (move f p s t))).prod ∈ V n := by
    let g := (MulAut.conj (word p s)).toMonoidHom.comp (FreeGroup.map f)
    have hg : g (l.map mid).prod ∈ V n := hi n g (Subgroup.mem_map_of_mem _ (hl ()))
    apply (test_iff _ _).mp
    simp only [mid_move _ (ha n)]
    rw [map_list_prod, List.map_map] at hg
    exact (test_iff _ _).mpr hg
  obtain ⟨n, hn⟩ := stable_tests V hm (fun _ : Unit => mid) (fun n _ a b => ha n _ (hd a) _ (hd b))
    (fun n _ a => (h n).cube _ (hd a)) hs
  refine ⟨n, fun m hnm x hx hxm => ?_⟩
  obtain ⟨l, hl⟩ := mid_repr _ (ha 0) x hx
  exact (transfer V hm hl n).mpr (hn m hnm l (fun _ => (transfer V hm hl m).mp hxm) ())

private def pick (i : ℕ) : F →* F :=
  FreeGroup.lift fun j => if i = j then FreeGroup.of 0 else 1

private def project (i : ℕ) : F →* F := (FreeGroup.map (fun _ : ℕ => i)).comp (pick i)

private lemma project_of (i j : ℕ) :
    project i (FreeGroup.of j) = if i = j then FreeGroup.of j else 1 := by
  by_cases h : i = j <;> simp [project, pick, h]

private lemma assemble (x : F) : ∃ s : Finset ℕ, ∀ t : Finset ℕ, s ⊆ t →
    ab x = ∏ i ∈ t, ab (project i x) := by
  induction x using FreeGroup.induction_on with
  | one => exact ⟨∅, by simp⟩
  | of j =>
    refine ⟨{j}, fun t ht => ?_⟩
    have hj : j ∈ t := ht (Finset.mem_singleton_self j)
    simp [project_of, hj, apply_ite ab]
  | inv_of j ih =>
    obtain ⟨s, hs⟩ := ih
    refine ⟨s, fun t ht => ?_⟩
    simp only [map_inv, hs t ht, Finset.prod_inv_distrib]
  | mul x y ih ik =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨u, hu⟩ := ik
    refine ⟨s ∪ u, fun t ht => ?_⟩
    rw [map_mul, hs t (Finset.union_subset_iff.mp ht).1, hu t (Finset.union_subset_iff.mp ht).2]
    simp only [map_mul, Finset.prod_mul_distrib]

include hm hi in
private lemma top_stable : ∃ n, ∀ m ≥ n, V m ≤ V n ⊔ D := by
  let S := Subgroup.zpowers (FreeGroup.of (0 : ℕ))
  let K (n) := (V n).comap S.subtype
  have hK : Monotone K := fun _ _ h => Subgroup.comap_mono (hm h)
  let U := ⨆ n, K n
  obtain ⟨a, ha⟩ := IsCyclic.exists_zpow_surjective (G := U)
  obtain ⟨n, hn⟩ := (Subgroup.mem_iSup_of_directed hK.directed_le).mp a.property
  have hu : U ≤ K n := by
    intro y hy
    obtain ⟨k, hk⟩ := ha ⟨y, hy⟩
    have he : (a.val ^ k : S) = y := congrArg Subtype.val hk
    rw [← he]
    exact (K n).zpow_mem hn _
  refine ⟨n, fun m _ x hx => ?_⟩
  have hker : ab.ker = D := Group.Abelianization.ker_of _
  rw [← hker, ← Subgroup.comap_map_eq]
  change ab x ∈ (V n).map ab
  obtain ⟨s, hs⟩ := assemble x
  rw [hs s le_rfl]
  apply Subgroup.prod_mem
  intro i _
  apply Subgroup.mem_map_of_mem
  have hp (y : F) : pick i y ∈ S := by
    induction y using FreeGroup.induction_on with
    | one => rw [map_one]; exact S.one_mem
    | of j =>
      rw [pick, FreeGroup.lift_apply_of]
      split
      · exact Subgroup.mem_zpowers _
      · exact S.one_mem
    | inv_of _ ih => rw [map_inv]; exact S.inv_mem ih
    | mul _ _ h₁ h₂ => rw [map_mul]; exact S.mul_mem h₁ h₂
  have ha : (⟨pick i x, hp x⟩ : S) ∈ K m := hi m (pick i) (Subgroup.mem_map_of_mem _ hx)
  have hb : pick i x ∈ V n := hu (le_iSup K m ha)
  exact hi n _ (Subgroup.mem_map_of_mem (FreeGroup.map (fun _ : ℕ => i)) hb)

include hm hi in
private lemma three_layers [∀ n, (V n).Normal] (h : ∀ n, Laws (QuotientGroup.mk' (V n))) :
    ∃ n, ∀ m ≥ n, V m ≤ V n := by
  let W (n) := V n ⊔ Z
  have hw : Monotone W := fun _ _ h => sup_le_sup_right (hm h) _
  have hiw (n) : IsFullyInvariant (W n) := by
    intro f
    rw [show W n = V n ⊔ Z from rfl, Subgroup.map_sup]
    exact sup_le_sup (hi n f) (Subgroup.map_le_iff_le_comap.mpr fun _ => mapZ f)
  let : ∀ n, (W n).Normal := fun n => normal (hiw n)
  have hz (n) : Z ≤ W n := le_sup_right
  have hl (n) : Laws (QuotientGroup.mk' (W n)) := by
    constructor
    · intro x hx
      have h3 := (h n).cube x hx
      rw [← map_pow] at h3 ⊢
      exact (QuotientGroup.eq_one_iff _).mpr
        (Subgroup.mem_sup_left ((QuotientGroup.eq_one_iff _).mp h3))
    · intro x hx y hy
      have e : QuotientGroup.mk' (W n) ⁅x, y⁆ = 1 :=
        (QuotientGroup.eq_one_iff _).mpr (hz n (Subgroup.commutator_mem_commutator hx hy))
      rw [e]
      exact Subgroup.one_mem _
  obtain ⟨a, ha⟩ := top_stable V hm hi
  obtain ⟨b, hb⟩ := middle_stable W hw hiw hl hz
  obtain ⟨c, hc⟩ := central_stable V hm hi h
  let n := max (max a b) c
  have han : a ≤ n := by unfold n; omega
  have hbn : b ≤ n := by unfold n; omega
  have hcn : c ≤ n := by unfold n; omega
  refine ⟨n, fun m hnm x hx => ?_⟩
  obtain ⟨u, hu, d, hd, rfl⟩ := Subgroup.mem_sup_of_normal_right.mp (ha m (han.trans hnm) hx)
  have hd' := ((V m).mul_mem_cancel_left (hm (han.trans hnm) hu)).mp hx
  obtain ⟨v, hv, z, hz', rfl⟩ := Subgroup.mem_sup_of_normal_right.mp
    (hb m (hbn.trans hnm) d hd (Subgroup.mem_sup_left hd'))
  have hzm := ((V m).mul_mem_cancel_left (hm (hbn.trans hnm) hv)).mp hd'
  exact (V n).mul_mem (hm han hu) ((V n).mul_mem (hm hbn hv)
    (hm hcn (hc m (hcn.trans hnm) z hz' hzm)))

private lemma countable_of_acc (L : Subgroup F)
    (h : ∀ W : ℕ → Subgroup F, Monotone W → (∀ n, IsFullyInvariant (W n)) →
      (∀ n, L ≤ W n) → ∃ n, ∀ m ≥ n, W m ≤ W n) :
    {V : Subgroup F | IsFullyInvariant V ∧ L ≤ V}.Countable := by
  classical
  let C (s : Finset F) := sInf {U : Subgroup F | IsFullyInvariant U ∧ L ≤ U ∧ ∀ x ∈ s, x ∈ U}
  apply (Set.countable_range C).mono
  rintro U ⟨hi, hl⟩
  obtain ⟨f, hf⟩ := (Set.to_countable (U : Set F)).exists_eq_range ⟨1, U.one_mem⟩
  let s (n : ℕ) := (Finset.range n).image f
  let W (n : ℕ) := C (s n)
  have hm : Monotone W := by
    intro n m hnm
    apply le_sInf
    rintro V ⟨hv, hL, hs⟩
    exact sInf_le ⟨hv, hL, fun x hx => hs x (Finset.image_subset_image (Finset.range_mono hnm) hx)⟩
  have hw (n) : IsFullyInvariant (W n) := by
    intro σ
    apply Subgroup.map_le_iff_le_comap.mpr
    intro x hx
    change σ x ∈ W n
    apply Subgroup.mem_sInf.mpr
    intro V hV
    exact hV.1 σ (Subgroup.mem_map_of_mem _ (Subgroup.mem_sInf.mp hx V hV))
  have hL (n) : L ≤ W n := le_sInf fun _ hv => hv.2.1
  obtain ⟨n, hn⟩ := h W hm hw hL
  refine ⟨s n, le_antisymm (sInf_le ⟨hi, hl, ?_⟩) ?_⟩
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    change f i ∈ (U : Set F)
    rw [hf]
    exact Set.mem_range_self _
  · intro x hx
    obtain ⟨i, rfl⟩ := (show x ∈ Set.range f by rw [← hf]; exact hx)
    apply hn (n + i + 1) (by omega)
    apply Subgroup.mem_sInf.mpr
    intro V hV
    exact hV.2.2 _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by omega), rfl⟩)

/-- If derived words have exponent dividing three and pairs of them have central commutator,
there are only countably many fully invariant overgroups of the laws. -/
public theorem countable_laws (G : Type) [Group G]
    (h : ∀ f : FreeGroup ℕ →* G, ∀ x ∈ commutator (FreeGroup ℕ), f x ^ 3 = 1 ∧
      ∀ y ∈ commutator (FreeGroup ℕ), ∀ z, Commute ⁅f x, f y⁆ (f z)) :
    {V : Subgroup (FreeGroup ℕ) | IsFullyInvariant V ∧
      (⨅ f : FreeGroup ℕ →* G, f.ker) ≤ V}.Countable := by
  apply countable_of_acc
  intro W hm hi hl
  let : ∀ n, (W n).Normal := fun n => normal (hi n)
  apply three_layers W hm hi
  intro n
  constructor
  · intro x hx
    rw [← map_pow]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hl n
    apply Subgroup.mem_iInf.mpr
    intro f
    rw [MonoidHom.mem_ker, map_pow]
    exact (h f x hx).1
  · intro x hx y hy
    apply Subgroup.mem_center_iff.mpr
    intro g
    obtain ⟨z, rfl⟩ := QuotientGroup.mk'_surjective (W n) g
    rw [← commutatorElement_eq_one_iff_mul_comm, ← map_commutatorElement]
    apply (QuotientGroup.eq_one_iff _).mpr
    apply hl n
    apply Subgroup.mem_iInf.mpr
    intro f
    rw [MonoidHom.mem_ker, map_commutatorElement, map_commutatorElement,
      commutatorElement_eq_one_iff_commute]
    exact ((h f x hx).2 y hy z).symm

end

end SparseLayers
