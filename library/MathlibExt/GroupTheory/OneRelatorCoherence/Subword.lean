/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.GroupTheory.OneRelatorCoherence.WindowEmbedding

/-!
# Proper subwords of a cyclically reduced relator
-/

@[expose] public section

namespace MathlibExt.GroupTheory.OneRelatorCoherence.Internal

open FreeGroup Weighted WindowEmbedding Multiplicative

namespace LetterSplit

variable {X : Type}

private theorem lift_wt (w : X → ℤ) (L : List (X × Bool)) :
    FreeGroup.lift (fun x => Multiplicative.ofAdd (w x)) (FreeGroup.mk L) =
      Multiplicative.ofAdd (wt w L) := by
  induction L with
  | nil => simp [wt, ← FreeGroup.one_eq_mk]
  | cons q L ih =>
    obtain ⟨x, b⟩ := q
    conv_lhs => rw [← List.singleton_append, ← FreeGroup.mul_mk, _root_.map_mul, ih]
    rw [wt, ofAdd_add]
    congr 1
    cases b with
    | true =>
      change FreeGroup.lift _ (FreeGroup.of x) = _
      simp [sg]
    | false =>
      change FreeGroup.lift _ (FreeGroup.of x)⁻¹ = _
      simp [sg]

private def es {X : Type} [DecidableEq X] (x : X) (L : List (X × Bool)) : ℤ :=
  wt (fun z => if z = x then 1 else 0) L

private theorem wt_two {X : Type} [DecidableEq X] (y x : X) (hxy : x ≠ y) (a b : ℤ)
    (L : List (X × Bool)) :
    wt (fun z => if z = y then a else if z = x then b else 0) L = a * es y L + b * es x L := by
  induction L with
  | nil => simp [es, wt]
  | cons q L ih =>
    obtain ⟨z, c⟩ := q
    have h1 : ∀ x, es x ((z, c) :: L) = sg c * (if z = x then 1 else 0) + es x L := fun _ => rfl
    rw [wt, ih, h1, h1]
    by_cases hy : z = y
    · subst hy
      simp only [ite_true, hxy.symm, ite_false]
      ring
    · by_cases hx : z = x
      · subst hx
        simp only [ite_true, hy, ite_false]
        ring
      · simp only [hx, hy, ite_false]
        ring

end LetterSplit

variable {X : Type} [DecidableEq X]

-- No nonempty contiguous proper subword maps to the identity.
def Simple (L : List (X × Bool)) {G : Type} [Group G] (φ : FreeGroup X →* G) : Prop :=
  ∀ A B C, L = A ++ B ++ C → B ≠ [] → B.length < L.length → φ (FreeGroup.mk B) ≠ 1

omit [DecidableEq X] in
private theorem kills {G : Type} [Group G] (φ : FreeGroup X →* G)
    {r v : FreeGroup X} (h : φ r = 1)
    (hv : PresentedGroup.mk ({r} : Set (FreeGroup X)) v = 1) : φ v = 1 := by
  have hle : Subgroup.normalClosure {r} ≤ φ.ker := by
    apply Subgroup.normalClosure_le_normal
    exact Set.singleton_subset_iff.mpr (MonoidHom.mem_ker.mpr h)
  exact hle ((QuotientGroup.eq_one_iff v).mp hv)

omit [DecidableEq X] in
private theorem wt_constant (L : List (X × Bool)) (w : X → ℤ) (a : X × Bool)
    (ha : ∀ p ∈ L, p = a) : wt w L = L.length * (sg a.2 * w a.1) := by
  induction L with
  | nil => simp [wt]
  | cons q L ih =>
    obtain rfl := ha q List.mem_cons_self
    obtain ⟨x, b⟩ := q
    rw [wt, ih fun p hp => ha p (List.mem_cons_of_mem _ hp), List.length_cons]
    push_cast
    ring

omit [DecidableEq X] in
private theorem oneLetter (L : List (X × Bool)) (y : X) (hL : IsReduced L)
    (hy : ∀ p ∈ L, p.1 = y) : ∃ b : Bool, ∀ p ∈ L, p = (y, b) := by
  induction L with
  | nil => exact ⟨true, by simp⟩
  | cons a L ih =>
    rw [FreeGroup.IsReduced, List.isChain_cons] at hL
    have ha := hy a List.mem_cons_self
    obtain ⟨b, hb⟩ := ih hL.2 fun p hp => hy _ (List.mem_cons_of_mem _ hp)
    cases L with
    | nil => exact ⟨a.2, fun p hp => by rw [List.mem_singleton.mp hp, ← ha]⟩
    | cons q L =>
      have h := hL.1 q (by simp) (ha.trans (hy q (by simp)).symm)
      rw [hb q List.mem_cons_self] at h
      exact ⟨b, fun p hp => (List.mem_cons.mp hp).elim
        (fun he => he.trans (Prod.ext ha h)) (hb p)⟩

omit [DecidableEq X] in
private theorem sg_ne (b : Bool) : sg b ≠ 0 := by cases b <;> simp [sg]

omit [DecidableEq X] in
private theorem oneLetter_no_split (A B : List (X × Bool)) (ha : A ≠ []) (hb : B ≠ [])
    (hred : IsReduced (A ++ B)) (y : X) (hy : ∀ p ∈ A ++ B, p.1 = y)
    (h : PresentedGroup.mk ({FreeGroup.mk (A ++ B)} : Set (FreeGroup X)) (FreeGroup.mk A) = 1) :
    False := by
  obtain ⟨b, hL⟩ := oneLetter _ y hred hy
  let w : X → ℤ := fun _ => sg b
  let f := FreeGroup.lift (fun z => ofAdd (w z))
  have hw (L : List (X × Bool)) (hl : ∀ p ∈ L, p = (y, b)) :
      f (FreeGroup.mk L) = ofAdd (L.length : ℤ) := by
    rw [show f = _ from rfl, LetterSplit.lift_wt, wt_constant L w _ hl]
    cases b <;> simp [sg, w]
  let j : Multiplicative ℤ →* Multiplicative (ZMod (A ++ B).length) :=
    (Int.castRingHom _).toAddMonoidHom.toMultiplicative
  have hj (k : ℕ) : j (ofAdd (k : ℤ)) = ofAdd (k : ZMod (A ++ B).length) := by
    change ofAdd ((k : ℤ) : ZMod (A ++ B).length) = _
    simp
  have hh : (j.comp f) (FreeGroup.mk (A ++ B)) = 1 := by
    rw [MonoidHom.comp_apply, hw _ hL, hj, ZMod.natCast_self]; rfl
  have ha' := kills _ hh h
  rw [MonoidHom.comp_apply, hw _ (fun p hp => hL p (List.mem_append_left _ hp)), hj] at ha'
  have hd : (A ++ B).length ∣ A.length := (ZMod.natCast_eq_zero_iff _ _).mp
    (congrArg toAdd ha')
  have := Nat.le_of_dvd (List.length_pos_iff.mpr ha) hd
  rw [List.length_append] at this
  have := List.length_pos_iff.mpr hb
  omega

private theorem nonempty_rew (L : List (X × Bool)) (hL : IsReduced L) (hne : L ≠ [])
    (y : X) (w : X → ℤ) (hy : w y ≠ 0) (h0 : wt w L = 0) :
    rew {y} w 0 L ≠ [] := by
  intro he
  have h : ∀ p ∈ L, p.1 = y := by
    rintro ⟨x, b⟩ hp
    by_contra hx
    obtain ⟨k, hk⟩ := exists_mem_rew {y} w 0 L x hx b hp
    rw [he] at hk; contradiction
  obtain ⟨b, hb⟩ := oneLetter L y hL h
  rw [wt_constant L w _ hb] at h0
  exact mul_ne_zero (Int.natCast_ne_zero.mpr ((List.length_pos_iff.mpr hne).ne'))
    (mul_ne_zero (sg_ne b) hy) h0

omit [DecidableEq X] in
private theorem weights (L : List (X × Bool)) (a b : X) (ha : ∃ c, (a, c) ∈ L)
    (hb : ∃ c, (b, c) ∈ L) (hne : a ≠ b) :
    ∃ (y : X) (w : X → ℤ), (∃ c, (y, c) ∈ L) ∧ w y ≠ 0 ∧ wt w L = 0 := by
  classical
  open LetterSplit in
    by_cases h : es b L = 0
    · exact ⟨b, _, hb, by simp, h⟩
    · refine ⟨a, fun z => if z = a then es b L else if z = b then -es a L else 0,
        ha, by simpa, ?_⟩
      rw [wt_two a b hne.symm]
      ring

omit [DecidableEq X] in
private theorem descendPrefix [Finite X] (A B : List (X × Bool))
    (ha : A ≠ []) (hb : B ≠ []) (hcr : IsCyclicallyReduced (A ++ B))
    (h : PresentedGroup.mk ({FreeGroup.mk (A ++ B)} : Set (FreeGroup X)) (FreeGroup.mk A) = 1)
    (y : X) (w : X → ℤ) (hocc : ∃ c, (y, c) ∈ A ++ B) (hy : w y ≠ 0)
    (hw : wt w (A ++ B) = 0) :
    ∃ (W : Type) (_ : DecidableEq W) (_ : Finite W) (P Q : List (W × Bool)),
      P ≠ [] ∧ Q ≠ [] ∧ IsCyclicallyReduced (P ++ Q) ∧
      (P ++ Q).length < (A ++ B).length ∧
      PresentedGroup.mk ({FreeGroup.mk (P ++ Q)} : Set (FreeGroup W)) (FreeGroup.mk P) = 1 := by
  classical
  have hA : wt w A = 0 := by
    have hk := kills (FreeGroup.lift (fun x => ofAdd (w x))) (by
      rw [LetterSplit.lift_wt, hw]; rfl) h
    rw [LetterSplit.lift_wt] at hk
    exact congrArg toAdd hk
  have hB : wt w B = 0 := by rw [wt_append, hA, zero_add] at hw; exact hw
  have hred := hcr.isReduced
  rw [FreeGroup.IsReduced, List.isChain_append] at hred
  have hneA := nonempty_rew A hred.1 ha y w hy hA
  have hneB := nonempty_rew B hred.2.1 hb y w hy hB
  let r := sub {y} w (FreeGroup.mk (A ++ B))
  let Z := {x : X // x ∉ ({y} : Set X)}
  let L := rew {y} w 0 (A ++ B)
  have hL : L = rew {y} w 0 A ++ rew {y} w 0 B := by
    unfold L
    rw [rew_append, hA, add_zero]
  have hsub := toSplit_sub {y} w y rfl (A ++ B) (fun _ _ hy => hy) hw
  have hcyc : IsCyclicallyReduced L :=
    isCyclicallyReduced_rew {y} w y rfl hy _ (fun _ _ hy => hy) hcr hw 0
  have hne : L ≠ [] := by rw [hL]; simp [hneA]
  obtain ⟨W, i1, i2, e, rI, _, _, hcrI, hm, β, hβ, hβof⟩ :=
    exists_window L hcyc hne r (by rw [show r = _ from rfl, hsub]; rfl)
      (by rw [show r = _ from rfl, hsub]; rfl)
  let k := (rew {y} w 0 A).length
  let P := rI.toWord.take k
  let Q := rI.toWord.drop k
  have hpq : P ++ Q = rI.toWord := List.take_append_drop _ _
  have hp : P.map (fun q => (e q.1, q.2)) = rew {y} w 0 A := by
    unfold P k
    rw [List.map_take, hm, hL, List.take_left]
  have hq : Q.map (fun q => (e q.1, q.2)) = rew {y} w 0 B := by
    unfold Q k
    rw [List.map_drop, hm, hL, List.drop_left]
  refine ⟨W, i1, i2, P, Q, fun h => hneA (by rw [← hp, h]; rfl),
    fun h => hneB (by rw [← hq, h]; rfl), by rwa [hpq], ?_, ?_⟩
  · rw [hpq, ← List.length_map (f := fun q : W × Bool => (e q.1, q.2)), hm]
    have he := length_rew {y} w 0 (A ++ B)
    obtain ⟨b, hmem⟩ := hocc
    have hpos : 0 < (A ++ B).countP (fun p => p.1 ∈ ({y} : Set X)) :=
      List.countP_pos_iff.mpr ⟨(y, b), hmem, by simp⟩
    unfold L
    omega
  · rw [hpq, FreeGroup.mk_toWord]
    apply hβ
    let γ : FreeGroup (Z × ℤ) →* FreeGroup (Option Z) := FreeGroup.lift fun q =>
      FreeGroup.of none ^ q.2 * FreeGroup.of (some q.1) * (FreeGroup.of none ^ q.2)⁻¹
    have he : β.comp (PresentedGroup.mk _) =
        (PresentedGroup.mk _).comp (γ.comp (FreeGroup.map e)) := by
      apply FreeGroup.ext_hom
      intro q
      unfold γ
      rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.of,
        FreeGroup.lift_apply_of]
      exact hβof q
    have hγ : γ (FreeGroup.mk (rew {y} w 0 A)) = sub {y} w (FreeGroup.mk A) := by
      have hh := rew_identity {y} w (sub {y} w) (fun j => FreeGroup.of none ^ j) y (fun j => by
        simp only [sub, FreeGroup.lift_apply_of, Set.mem_singleton_iff, dite_true, zpow_add])
        γ (by
          rintro ⟨⟨x, hx⟩, j⟩
          simp only [γ, FreeGroup.lift_apply_of, sub, hx, dite_false, zpow_add]; group)
        A (fun _ _ h => h) 0
      rwa [hA, add_zero, zpow_zero, one_mul, mul_one] at hh
    have h₁ := DFunLike.congr_fun he (FreeGroup.mk P)
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, MonoidHom.comp_apply, FreeGroup.map.mk,
      hp, hγ] at h₁
    rw [h₁, _root_.map_one]
    exact kills ((PresentedGroup.mk ({r} : Set (FreeGroup (Option Z)))).comp (sub {y} w))
      (PresentedGroup.one_of_mem (Set.mem_singleton r)) h

private theorem no_split (n : ℕ) : ∀ (Y : Type) [Finite Y]
    (A B : List (Y × Bool)), (A ++ B).length = n → A ≠ [] → B ≠ [] →
    IsCyclicallyReduced (A ++ B) →
    PresentedGroup.mk ({FreeGroup.mk (A ++ B)} : Set (FreeGroup Y)) (FreeGroup.mk A) ≠ 1 := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    classical
    intro Y _ A B hn ha hb hcr h
    obtain ⟨⟨a, c⟩, hmem⟩ := List.exists_mem_of_ne_nil A ha
    by_cases h1 : ∀ p ∈ A ++ B, p.1 = a
    · exact oneLetter_no_split A B ha hb hcr.isReduced a h1 h
    push Not at h1
    obtain ⟨⟨b, d⟩, hbd, hba⟩ := h1
    obtain ⟨y, w, hocc, hy, hw⟩ := weights (A ++ B) b a ⟨d, hbd⟩
      ⟨c, List.mem_append_left _ hmem⟩ hba
    obtain ⟨W, _, _, P, Q, hp, hq, hc, hlt, hk⟩ := descendPrefix A B ha hb hcr h y w hocc hy hw
    exact ih _ (hlt.trans_eq hn) W P Q rfl hp hq hc hk

-- The cyclically reduced defining loop is simple in its presentation.
theorem simple_relator [Finite X] (r : FreeGroup X) (hr : IsCyclicallyReduced r.toWord) :
    Simple r.toWord (PresentedGroup.mk ({r} : Set (FreeGroup X))) := by
  intro A B C he hne hlt hk
  have hca : C ++ A ≠ [] := by
    rw [he, List.length_append, List.length_append] at hlt
    exact List.length_pos_iff.mp (by rw [List.length_append]; omega)
  have hrot : r.toWord.rotate A.length = B ++ (C ++ A) := by
    rw [he, List.append_assoc, List.rotate_append_length_eq, List.append_assoc]
  obtain ⟨hc, g, hg⟩ :=
    MathlibExt.GroupTheory.Internal.Freiheitssatz.rotate_props r.toWord hr A.length
  rw [hrot] at hc hg
  rw [FreeGroup.mk_toWord] at hg
  apply no_split _ X B (C ++ A) rfl hne hca hc
  rw [hg]
  exact (congrArg (MathlibExt.GroupTheory.Internal.Freiheitssatz.conjEquiv r g) hk).trans
    (_root_.map_one _)

end MathlibExt.GroupTheory.OneRelatorCoherence.Internal
