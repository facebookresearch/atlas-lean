/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Data.Finset.Basic

public import Mathlib.Data.Finset.Defs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Push

@[expose] public section

namespace MetaMathlibExt

section

private theorem preTrans {Alt : Type} (R : Alt → Alt → Prop)
    (h : IsPreorder Alt R) {x y z : Alt} (h1 : R x y) (h2 : R y z) : R x z := by
  have := IsPreorder.toIsTrans (self := h)
  exact IsTrans.trans x y z h1 h2

private theorem ballotDom {Alt Voter : Type} (electorate : Finset Voter)
    (f : Voter → Alt → Nat) :
    ∀ v ∈ electorate, IsPreorder Alt (fun x y => f v x ≤ f v y) ∧
      ∀ x y : Alt, (fun x y => f v x ≤ f v y) x y ∨
        (fun x y => f v x ≤ f v y) y x := by
  intro v _
  refine ⟨?_, fun x y => le_total _ _⟩
  have : Std.Refl (fun x y => f v x ≤ f v y) := ⟨fun _ => le_refl _⟩
  have : IsTrans Alt (fun x y => f v x ≤ f v y) := ⟨fun _ _ _ a b => le_trans a b⟩
  exact IsPreorder.mk

private theorem ballotStrict {Alt Voter : Type} (f : Voter → Alt → Nat) (v : Voter)
    (a b : Alt) :
    ((fun x y => f v x ≤ f v y) a b ∧ ¬ (fun x y => f v x ≤ f v y) b a) ↔
      f v a < f v b := by
  change (f v a ≤ f v b ∧ ¬ f v b ≤ f v a) ↔ f v a < f v b
  constructor <;> intro h <;> omega

private def Dom {Alt Voter : Type} (electorate : Finset Voter)
    (P : Voter → Alt → Alt → Prop) : Prop :=
  ∀ v ∈ electorate, IsPreorder Alt (P v) ∧ ∀ x y : Alt, P v x y ∨ P v y x

private def StrongDec {Alt Voter : Type} (electorate : Finset Voter)
    (F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop))
    (G : Finset Voter) (p q : Alt) : Prop :=
  ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
    (∀ v ∈ G, P v p q ∧ ¬ P v q p) → F P p q ∧ ¬ F P q p

private def WeakDec {Alt Voter : Type} (electorate : Finset Voter)
    (F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop))
    (G : Finset Voter) (p q : Alt) : Prop :=
  ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
    (∀ v ∈ G, P v p q ∧ ¬ P v q p) →
    (∀ v ∈ electorate, v ∉ G → P v q p ∧ ¬ P v p q) →
    F P p q ∧ ¬ F P q p

private theorem d1_to_d2 {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter} {p q : Alt}
    (h : StrongDec electorate F G p q) : WeakDec electorate F G p q := by
  intro P hDom hG _
  exact h P hDom hG

/-- If `R` strictly ranks `a` above `b` (`R a b` and not `R b a`) and `m < n`, then the order
`≤` on the values `m, n` agrees with `R` on the pair: `m ≤ n ↔ R a b` and `n ≤ m ↔ R b a`. -/
private theorem pairAgree_of_strict {Alt : Type} {R : Alt → Alt → Prop} {a b : Alt} {m n : Nat}
    (hR : R a b ∧ ¬ R b a) (h : m < n) : (m ≤ n ↔ R a b) ∧ (n ≤ m ↔ R b a) :=
  ⟨iff_of_true h.le hR.1, iff_of_false (Nat.not_le.mpr h) hR.2⟩

/-- Let `R` satisfy `R a b ∨ R b a`, and let `m n : ℕ` satisfy `m < n` if `R` strictly ranks `a`
above `b`, `n < m` if `R` strictly ranks `b` above `a`, and `m = n` if neither holds. Then the
order `≤` on `m, n` agrees with `R` on the pair: `m ≤ n ↔ R a b` and `n ≤ m ↔ R b a`. -/
private theorem pairAgree_of_cases {Alt : Type} {R : Alt → Alt → Prop} {a b : Alt} {m n : Nat}
    (hTot : R a b ∨ R b a) (hab : R a b ∧ ¬ R b a → m < n) (hba : R b a ∧ ¬ R a b → n < m)
    (heq : ¬ (R a b ∧ ¬ R b a) → ¬ (R b a ∧ ¬ R a b) → m = n) :
    (m ≤ n ↔ R a b) ∧ (n ≤ m ↔ R b a) := by
  by_cases h1 : R a b ∧ ¬ R b a
  · exact pairAgree_of_strict h1 (hab h1)
  · by_cases h2 : R b a ∧ ¬ R a b
    · exact (pairAgree_of_strict h2 (hba h2)).symm
    · have hmn := heq h1 h2
      have hRab : R a b := by
        by_contra hc
        exact h2 ⟨hTot.resolve_left hc, hc⟩
      have hRba : R b a := by
        by_contra hc
        exact h1 ⟨hTot.resolve_right hc, hc⟩
      exact ⟨iff_of_true hmn.le hRab, iff_of_true hmn.ge hRba⟩

-- Preserve the comparison of a and c, inserting b strictly between them in G.
-- Outside G, put b above both alternatives or below both, as chosen by outsideTop.
private theorem exists_spreadProfile {Alt Voter : Type} {electorate G : Finset Voter}
    {P : Voter → Alt → Alt → Prop} {a b c : Alt} (outsideTop : Bool)
    (hab : a ≠ b) (hbc : b ≠ c) (hac : a ≠ c)
    (hDom : Dom electorate P) (hG : ∀ t ∈ G, P t a c ∧ ¬ P t c a) :
    ∃ Q, Dom electorate Q ∧
      (∀ t ∈ electorate, (Q t a c ↔ P t a c) ∧ (Q t c a ↔ P t c a)) ∧
      (∀ t ∈ G, Q t a b ∧ ¬ Q t b a) ∧ (∀ t ∈ G, Q t b c ∧ ¬ Q t c b) ∧
      ∀ t ∉ G, if outsideTop then (Q t b a ∧ ¬ Q t a b) ∧ (Q t b c ∧ ¬ Q t c b)
        else (Q t a b ∧ ¬ Q t b a) ∧ (Q t c b ∧ ¬ Q t b c) := by
  classical
  let f : Voter → Alt → Nat := fun t x =>
    if t ∈ G then (if x = a then 0 else if x = b then 1 else 2)
    else if x = b then (if outsideTop then 0 else 3)
    else if x = a then (if P t c a ∧ ¬ P t a c then 2 else 1)
    else if P t a c ∧ ¬ P t c a then 2 else 1
  refine ⟨_, ballotDom electorate f, ?_, ?_, ?_, ?_⟩
  · intro t ht
    by_cases htG : t ∈ G
    · exact pairAgree_of_strict (hG t htG) (by simp [f, htG, hac.symm, hbc.symm])
    · refine pairAgree_of_cases ((hDom t ht).2 a c) ?_ ?_ ?_
      · rintro ⟨h₁, h₂⟩
        simp [f, htG, hab, hbc.symm, hac.symm, h₁, h₂]
      · rintro ⟨h₁, h₂⟩
        simp [f, htG, hab, hbc.symm, hac.symm, h₁, h₂]
      · intro h₁ h₂
        simp [f, htG, hab, hbc.symm, hac.symm, h₁, h₂]
  · intro t ht
    exact (ballotStrict f t a b).mpr (by simp [f, ht, hab.symm])
  · intro t ht
    exact (ballotStrict f t b c).mpr (by simp [f, ht, hab.symm, hbc.symm, hac.symm])
  · intro t ht
    have bound (x : Alt) (hx : x ≠ b) : 0 < f t x ∧ f t x < 3 := by
      simp only [f, ht, hx, ↓reduceIte]
      split_ifs <;> decide
    cases outsideTop
    · have hb : f t b = 3 := by simp [f, ht]
      exact ⟨(ballotStrict f t a b).mpr ((bound a hab).2.trans_eq hb.symm),
        (ballotStrict f t c b).mpr ((bound c hbc.symm).2.trans_eq hb.symm)⟩
    · have hb : f t b = 0 := by simp [f, ht]
      exact ⟨(ballotStrict f t b a).mpr (hb.trans_lt (bound a hab).1),
        (ballotStrict f t b c).mpr (hb.trans_lt (bound c hbc.symm).1)⟩

private theorem strict_of_trans_of_agree {Alt : Type} {R S : Alt → Alt → Prop} {a b c : Alt}
    (hR : IsPreorder Alt R) (hab : R a b) (hbc : R b c ∧ ¬ R c b)
    (hagree : (R a c ↔ S a c) ∧ (R c a ↔ S c a)) : S a c ∧ ¬ S c a :=
  ⟨hagree.1.mp (preTrans _ hR hab hbc.1), fun hca =>
    hbc.2 (preTrans _ hR (hagree.2.mpr hca) hab)⟩

private theorem spreadA {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter}
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {u v : Alt} {w : Alt} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hD : WeakDec electorate F G u v) :
    StrongDec electorate F G u w := by
  intro P hDom hGuw
  obtain ⟨Q, hDomQ, hagree, hGuv, hGvw, hOut⟩ :=
    exists_spreadProfile (outsideTop := true) huv hwv.symm hwu.symm hDom hGuw
  have hSocUV := hD Q hDomQ hGuv (fun t _ ht => (hOut t ht).1)
  have hSocVW := hPareto Q v w hDomQ (fun t _ => by
    by_cases ht : t ∈ G
    · exact hGvw t ht
    · exact (hOut t ht).2)
  exact strict_of_trans_of_agree (hUniv Q hDomQ).1 hSocUV.1 hSocVW
    (hIIA Q P u w hDomQ hDom hagree)

private theorem spreadB {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter}
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {u v : Alt} {w : Alt} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hD : WeakDec electorate F G u v) :
    StrongDec electorate F G w v := by
  intro P hDom hGwv
  obtain ⟨Q, hDomQ, hagree, hGwu, hGuv, hOut⟩ :=
    exists_spreadProfile (outsideTop := false) hwu huv hwv hDom hGwv
  have hSocUV := hD Q hDomQ hGuv (fun t _ ht => (hOut t ht).2)
  have hSocWU := hPareto Q w u hDomQ (fun t _ => by
    by_cases ht : t ∈ G
    · exact hGwu t ht
    · exact (hOut t ht).1)
  exact strict_of_trans_of_agree (hUniv Q hDomQ).1 hSocWU.1 hSocUV
    (hIIA Q P w v hDomQ hDom hagree)

private theorem transferA {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter}
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {u v w : Alt} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hD : StrongDec electorate F G u v) :
    StrongDec electorate F G u w :=
  spreadA hUniv hPareto hIIA huv hwu hwv (d1_to_d2 hD)

private theorem transferB {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter}
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {u v w : Alt} (huv : u ≠ v) (hwu : w ≠ u) (hwv : w ≠ v)
    (hD : StrongDec electorate F G u v) :
    StrongDec electorate F G w v :=
  spreadB hUniv hPareto hIIA huv hwu hwv (d1_to_d2 hD)

private theorem composeD1 {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter}
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {u z v : Alt} (huz : u ≠ z) (hzv : z ≠ v) (huv : u ≠ v)
    (h1 : StrongDec electorate F G u z) (h2 : StrongDec electorate F G z v) :
    StrongDec electorate F G u v := by
  intro P hDom hGuv
  obtain ⟨Q, hDomQ, hagree, hGuz, hGzv, _⟩ :=
    exists_spreadProfile (outsideTop := false) huz hzv huv hDom hGuv
  have hSocUZ := h1 Q hDomQ hGuz
  have hSocZV := h2 Q hDomQ hGzv
  exact strict_of_trans_of_agree (hUniv Q hDomQ).1 hSocUZ.1 hSocZV
    (hIIA Q P u v hDomQ hDom hagree)

private theorem pivotEx {Alt : Type} {a0 b0 c0 p q : Alt}
    (hab : a0 ≠ b0) (hac : a0 ≠ c0) (hbc : b0 ≠ c0) :
    ∃ z, z ≠ p ∧ z ≠ q := by
  by_cases h1 : a0 ≠ p ∧ a0 ≠ q
  · exact ⟨a0, h1⟩
  · by_cases h2 : b0 ≠ p ∧ b0 ≠ q
    · exact ⟨b0, h2⟩
    · by_cases h3 : c0 ≠ p ∧ c0 ≠ q
      · exact ⟨c0, h3⟩
      · have e1 : a0 = p ∨ a0 = q := by
          by_contra hc
          push_neg at hc
          exact h1 hc
        have e2 : b0 = p ∨ b0 = q := by
          by_contra hc
          push_neg at hc
          exact h2 hc
        have e3 : c0 = p ∨ c0 = q := by
          by_contra hc
          push_neg at hc
          exact h3 hc
        rcases e1 with rfl | rfl <;> rcases e2 with rfl | rfl <;>
          rcases e3 with rfl | rfl <;>
          first | exact absurd rfl hab | exact absurd rfl hac | exact absurd rfl hbc

private theorem expand {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter} (hG : G ⊆ electorate) (hGne : G.Nonempty)
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    {a0 b0 c0 : Alt} (hab : a0 ≠ b0) (hac : a0 ≠ c0) (hbc : b0 ≠ c0)
    {p q : Alt} (hpq : p ≠ q) (hD : WeakDec electorate F G p q) :
    ∀ x y, StrongDec electorate F G x y := by
  classical
  obtain ⟨z, hzp, hzq⟩ := pivotEx hab hac hbc (p := p) (q := q)
  have hDpz : StrongDec electorate F G p z :=
    spreadA hUniv hPareto hIIA hpq hzp hzq hD
  have hDzq : StrongDec electorate F G z q :=
    spreadB hUniv hPareto hIIA hpq hzp hzq hD
  have hDpq : StrongDec electorate F G p q :=
    composeD1 hUniv hIIA (Ne.symm hzp) hzq hpq hDpz hDzq
  have hDqz : StrongDec electorate F G q z :=
    transferB hUniv hPareto hIIA (Ne.symm hzp) (Ne.symm hpq) (Ne.symm hzq) hDpz
  have hDzp : StrongDec electorate F G z p :=
    transferA hUniv hPareto hIIA hzq (Ne.symm hzp) hpq hDzq
  have row : ∀ s, s ≠ z → StrongDec electorate F G s z := by
    intro s hs
    by_cases hsp : s = p
    · subst hsp
      exact hDpz
    · by_cases hsq : s = q
      · subst hsq
        exact hDqz
      · exact transferA hUniv hPareto hIIA hsq (Ne.symm hs) hzq
          (transferB hUniv hPareto hIIA hpq hsp hsq hDpq)
  have col : ∀ t, t ≠ z → StrongDec electorate F G z t := by
    intro t ht
    by_cases htp : t = p
    · subst htp
      exact hDzp
    · by_cases htq : t = q
      · subst htq
        exact hDzq
      · exact transferB hUniv hPareto hIIA (Ne.symm htp) hzp (Ne.symm ht)
          (transferA hUniv hPareto hIIA hpq htp htq hDpq)
  intro x y
  by_cases hxy : x = y
  · subst hxy
    intro P hDom hGxx
    obtain ⟨d, hd⟩ := hGne
    have hc := hGxx d hd
    have hr := (hDom d (hG hd)).1.refl x
    exact absurd hr hc.2
  · by_cases hxz : x = z
    · subst hxz
      exact col y (Ne.symm hxy)
    · by_cases hyz : y = z
      · subst hyz
        exact row x hxz
      · exact composeD1 hUniv hIIA hxz (Ne.symm hyz) hxy (row x hxz) (col y hyz)

private theorem contract {Alt Voter : Type} {electorate : Finset Voter}
    {F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop)}
    {G : Finset Voter} (hG : G ⊆ electorate)
    (hD : ∀ x y, StrongDec electorate F G x y)
    {a b c : Alt} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hUniv : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      Dom electorate P → Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    (v1 : Voter) (hv1 : v1 ∈ G) (v2 : Voter) (hv2 : v2 ∈ G) (h12 : v1 ≠ v2) :
    ∃ G', G' ⊂ G ∧ G' ⊆ electorate ∧ (∀ x y, StrongDec electorate F G' x y) ∧
      G'.Nonempty := by
  classical
  have hde : DecidableEq Voter := fun x y => Classical.propDecidable (x = y)
  set f : Voter → Alt → Nat := fun t x =>
    if t = v1 then (if x = a then 0 else if x = b then 1 else if x = c then 2 else 3)
    else if t ∈ G then (if x = b then 0 else if x = c then 1 else if x = a then 2 else 3)
    else (if x = c then 0 else if x = a then 1 else if x = b then 2 else 3) with hf
  have hDomQ : Dom electorate (fun v x y => f v x ≤ f v y) :=
    ballotDom electorate f
  have hGbc : ∀ t ∈ G, (fun x y => f t x ≤ f t y) b c ∧
      ¬ (fun x y => f t x ≤ f t y) c b := by
    intro t ht
    by_cases heq : t = v1
    · have eb : f t b = 1 := by
        simp only [hf, heq, (Ne.symm hab), ite_true, ite_false]
      have ec : f t c = 2 := by
        simp only [hf, heq, (Ne.symm hac), (Ne.symm hbc), ite_true, ite_false]
      exact (ballotStrict f t b c).mpr (by omega)
    · have eb : f t b = 0 := by
        simp only [hf, heq, ht, ite_true, ite_false]
      have ec : f t c = 1 := by
        simp only [hf, heq, ht, (Ne.symm hbc), ite_true, ite_false]
      exact (ballotStrict f t b c).mpr (by omega)
  have hSoc := hD b c _ hDomQ hGbc
  have hPreQ := (hUniv _ hDomQ).1
  have hTot := (hUniv _ hDomQ).2 a b
  by_cases hFab : F (fun v x y => f v x ≤ f v y) a b
  · have hD2 : WeakDec electorate F {v1} a c := by
      intro P' hDom' hE hOut
      have hagree : ∀ t ∈ electorate,
          ((fun v x y => f v x ≤ f v y) t a c ↔ P' t a c) ∧
          ((fun v x y => f v x ≤ f v y) t c a ↔ P' t c a) := by
        intro t ht
        by_cases heq : t = v1
        · have ea : f t a = 0 := by
            simp only [hf, heq, ite_true]
          have ec : f t c = 2 := by
            simp only [hf, heq, (Ne.symm hac), (Ne.symm hbc), ite_true, ite_false]
          exact pairAgree_of_strict (hE t (Finset.mem_singleton.mpr heq)) (by omega)
        · have hP := hOut t ht (by rw [Finset.mem_singleton]; exact heq)
          by_cases htG : t ∈ G
          · have ec : f t c = 1 := by
              simp only [hf, heq, htG, (Ne.symm hbc), ite_true, ite_false]
            have ea : f t a = 2 := by
              simp only [hf, heq, htG, hab, hac, ite_true, ite_false]
            exact (pairAgree_of_strict hP (by omega)).symm
          · have ec : f t c = 0 := by
              simp only [hf, heq, htG, ite_true, ite_false]
            have ea : f t a = 1 := by
              simp only [hf, heq, htG, hac, ite_true, ite_false]
            exact (pairAgree_of_strict hP (by omega)).symm
      exact strict_of_trans_of_agree hPreQ hFab hSoc (hIIA _ P' a c hDomQ hDom' hagree)
    have hEsub : ({v1} : Finset Voter) ⊆ electorate :=
      Finset.singleton_subset_iff.mpr (hG hv1)
    have hEss : ({v1} : Finset Voter) ⊂ G :=
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.singleton_subset_iff.mpr hv1, by
        intro hEq
        have hmem : v2 ∈ ({v1} : Finset Voter) := by rw [hEq]; exact hv2
        rw [Finset.mem_singleton] at hmem
        exact h12 hmem.symm⟩
    refine ⟨{v1}, hEss, hEsub, ?_, Finset.singleton_nonempty v1⟩
    exact expand hEsub (Finset.singleton_nonempty v1) hUniv hPareto hIIA hab hac
      hbc hac hD2
  · have hFba : F (fun v x y => f v x ≤ f v y) b a := hTot.resolve_left hFab
    have hstrict : F (fun v x y => f v x ≤ f v y) b a ∧
        ¬ F (fun v x y => f v x ≤ f v y) a b := ⟨hFba, hFab⟩
    have hD2 : WeakDec electorate F (G.erase v1) b a := by
      intro P' hDom' hF hOut
      have hagree : ∀ t ∈ electorate,
          ((fun v x y => f v x ≤ f v y) t b a ↔ P' t b a) ∧
          ((fun v x y => f v x ≤ f v y) t a b ↔ P' t a b) := by
        intro t ht
        by_cases heq : t = v1
        · have hP := hOut t ht (by
            intro h
            rw [Finset.mem_erase] at h
            exact h.1 heq)
          have eb : f t b = 1 := by
            simp only [hf, heq, (Ne.symm hab), ite_true, ite_false]
          have ea : f t a = 0 := by
            simp only [hf, heq, ite_true]
          exact (pairAgree_of_strict hP (by omega)).symm
        · by_cases htG : t ∈ G
          · have hPm := hF t (Finset.mem_erase.mpr ⟨heq, htG⟩)
            have eb : f t b = 0 := by
              simp only [hf, heq, htG, ite_true, ite_false]
            have ea : f t a = 2 := by
              simp only [hf, heq, htG, hab, hac, ite_true, ite_false]
            exact pairAgree_of_strict hPm (by omega)
          · have hP := hOut t ht (by
              intro h
              rw [Finset.mem_erase] at h
              exact htG h.2)
            have eb : f t b = 2 := by
              simp only [hf, heq, htG, hbc,
                (Ne.symm hab), ite_true, ite_false]
            have ea : f t a = 1 := by
              simp only [hf, heq, htG, hac, ite_true, ite_false]
            exact (pairAgree_of_strict hP (by omega)).symm
      have htrans := hIIA _ P' b a hDomQ hDom' hagree
      exact ⟨htrans.1.mp hstrict.1, fun h => hstrict.2 (htrans.2.mpr h)⟩
    have hFsub : G.erase v1 ⊆ electorate := (Finset.erase_subset v1 G).trans hG
    have hFss : G.erase v1 ⊂ G := Finset.erase_ssubset hv1
    have hFne : (G.erase v1).Nonempty :=
      ⟨v2, Finset.mem_erase.mpr ⟨Ne.symm h12, hv2⟩⟩
    refine ⟨G.erase v1, hFss, hFsub, ?_, hFne⟩
    exact expand hFsub hFne hUniv hPareto hIIA hab hac hbc (Ne.symm hab) hD2
/-- **Arrow's impossibility theorem for weak preferences.** Let $A$ be a type of alternatives
containing three distinct elements, and let $E$ be a finite nonempty set of voters. A profile
$P$ assigns to every voter $v$ a relation $P_v$ on $A$; it is admissible if, for every $v \in E$,
$P_v$ is a total preorder (reflexive, transitive, and $P_v(x, y)$ or $P_v(y, x)$ for all
$x, y \in A$). For a relation $R$ on $A$, say $R$ strictly ranks $a$ above $b$ if $R(a, b)$ holds
and $R(b, a)$ does not. Then there is no map $F$, sending each profile $P$ to a relation $F(P)$
on $A$, with all of the following properties. (Unrestricted domain) $F(P)$ is a total preorder
for every admissible $P$. (Pareto) For every admissible $P$ and all $a, b \in A$, if $P_v$
strictly ranks $a$ above $b$ for every $v \in E$, then $F(P)$ strictly ranks $a$ above $b$.
(Independence of irrelevant alternatives) For all admissible $P, Q$ and $a, b \in A$, if
$P_v(a, b) \iff Q_v(a, b)$ and $P_v(b, a) \iff Q_v(b, a)$ for every $v \in E$, then
$F(P)(a, b) \iff F(Q)(a, b)$ and $F(P)(b, a) \iff F(Q)(b, a)$. (Non-dictatorship) For every
$d \in E$ there are an admissible $P$ and $a, b \in A$ such that $P_d$ strictly ranks $a$ above
$b$ but $F(P)$ does not.

Source: https://en.wikipedia.org/wiki/Arrow%27s_impossibility_theorem (statement
`arrow-impossibility-s1`). Proves `Wanted` entry `arrowImpossibility`.
-/
theorem arrowImpossibility : ∀ {Alt Voter : Type}
    (electorate : Finset Voter)
    (F : (Voter → Alt → Alt → Prop) → (Alt → Alt → Prop))
    (hexists : ∃ a b c : Alt, a ≠ b ∧ a ≠ c ∧ b ≠ c)
    (hNonempty : ∃ d, d ∈ electorate)
    (hUniv : ∀ P : Voter → Alt → Alt → Prop,
      (∀ v ∈ electorate, IsPreorder Alt (P v) ∧ ∀ x y : Alt, P v x y ∨ P v y x) →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x)
    (hPareto : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      (∀ v ∈ electorate, IsPreorder Alt (P v) ∧ ∀ x y : Alt, P v x y ∨ P v y x) →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a)
    (hIIA : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt),
      (∀ v ∈ electorate, IsPreorder Alt (P v) ∧ ∀ x y : Alt, P v x y ∨ P v y x) →
      (∀ v ∈ electorate, IsPreorder Alt (Q v) ∧ ∀ x y : Alt, Q v x y ∨ Q v y x) →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a))
    (hNoDict : ∀ d ∈ electorate, ∃ (P : Voter → Alt → Alt → Prop) (a b : Alt),
      (∀ v ∈ electorate, IsPreorder Alt (P v) ∧ ∀ x y : Alt, P v x y ∨ P v y x) ∧
      (P d a b ∧ ¬ P d b a) ∧ ¬ (F P a b ∧ ¬ F P b a)),
    False := by
  intro Alt Voter electorate F hexists hNonempty hUniv hPareto hIIA hNoDict
  classical
  obtain ⟨a0, b0, c0, hab, hac, hbc⟩ := hexists
  have hUniv' : ∀ P : Voter → Alt → Alt → Prop, Dom electorate P →
      IsPreorder Alt (F P) ∧ ∀ x y : Alt, F P x y ∨ F P y x :=
    fun P h => hUniv P h
  have hPareto' : ∀ (P : Voter → Alt → Alt → Prop) (a b : Alt), Dom electorate P →
      (∀ v ∈ electorate, P v a b ∧ ¬ P v b a) → F P a b ∧ ¬ F P b a :=
    fun P a b h => hPareto P a b h
  have hIIA' : ∀ (P Q : Voter → Alt → Alt → Prop) (a b : Alt), Dom electorate P →
      Dom electorate Q →
      (∀ v ∈ electorate, (P v a b ↔ Q v a b) ∧ (P v b a ↔ Q v b a)) →
      (F P a b ↔ F Q a b) ∧ (F P b a ↔ F Q b a) :=
    fun P Q a b h1 h2 h3 => hIIA P Q a b h1 h2 h3
  have hAll : ∀ x y, StrongDec electorate F electorate x y := by
    intro x y P hDom h
    exact hPareto' P x y hDom h
  have hdict : ∀ (n : Nat) (G : Finset Voter), G ⊆ electorate →
      (∀ x y, StrongDec electorate F G x y) → G.Nonempty →
      G.card ≤ n → ∃ d, d ∈ electorate ∧ ∀ x y, StrongDec electorate F {d} x y := by
    intro n
    induction n with
    | zero =>
      intro G hG hD hne hle
      have h0 : G.card = 0 := Nat.le_zero.mp hle
      rw [Finset.card_eq_zero] at h0
      obtain ⟨d, hd⟩ := hne
      rw [h0] at hd
      exact absurd hd (Finset.notMem_empty d)
    | succ n ih =>
      intro G hG hD hne hle
      by_cases hcard : G.card ≤ 1
      · obtain ⟨d, hd⟩ := hne
        have huniq : ∀ x ∈ G, x = d :=
          fun x hx => Finset.card_le_one.mp hcard x hx d hd
        have hGeq : G = {d} := Finset.eq_singleton_iff_unique_mem.mpr ⟨hd, huniq⟩
        subst hGeq
        exact ⟨d, hG hd, hD⟩
      · push_neg at hcard
        obtain ⟨v1, hv1, v2, hv2, h12⟩ := Finset.one_lt_card.mp hcard
        obtain ⟨G', hss, hsub, hD', hne'⟩ :=
          contract hG hD hab hac hbc hUniv' hPareto' hIIA' v1 hv1 v2 hv2 h12
        have hlt : G'.card < G.card := Finset.card_lt_card hss
        have hle' : G'.card ≤ n := by omega
        exact ih G' hsub hD' hne' hle'
  obtain ⟨d, hd⟩ := hNonempty
  obtain ⟨w, hw, hDw⟩ := hdict electorate.card electorate (Finset.Subset.refl _)
    hAll ⟨d, hd⟩ (le_refl _)
  obtain ⟨P, a, b, hDomP, hPd, hnF⟩ := hNoDict w hw
  have hsing : ∀ v ∈ ({w} : Finset Voter), P v a b ∧ ¬ P v b a := by
    intro v hv
    rw [Finset.mem_singleton] at hv
    subst hv
    exact hPd
  exact hnF (hDw a b P hDomP hsing)

end

end MetaMathlibExt
