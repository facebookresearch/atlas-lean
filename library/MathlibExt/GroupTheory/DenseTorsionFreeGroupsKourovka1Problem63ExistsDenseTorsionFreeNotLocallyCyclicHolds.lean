/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Defs
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Colimit.DirectLimit
import Mathlib.GroupTheory.PushoutI
import Mathlib.GroupTheory.SemidirectProduct
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Tactic.Group

/-!
# Dense torsion-free groups that are not locally cyclic

This module proves `existsDenseTorsionFreeNotLocallyCyclic_holds`.
-/

@[expose] public section

namespace MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted

section Helpers

open Monoid

section Pushout

variable {ι : Type} {F : ι → Type} {A : Type} [∀ i, Group (F i)] [Group A]
variable (f : ∀ i, A →* F i)

private def word (l : List (Σ i, F i)) : PushoutI f :=
  (l.map fun a => PushoutI.of a.1 a.2).prod

private lemma word_append (l r : List (Σ i, F i)) :
    word f (l ++ r) = word f l * word f r := by
  simp [word]

private lemma word_exists [Nonempty ι] (x : PushoutI f) :
    ∃ l, x = word f l := by
  induction x using PushoutI.induction_on with
  | of i a => exact ⟨[⟨i, a⟩], by simp [word]⟩
  | base a =>
    let i : ι := Classical.choice inferInstance
    exact ⟨[⟨i, f i a⟩], by simp [word, PushoutI.of_apply_eq_base]⟩
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨r, rfl⟩ := hy
    exact ⟨l ++ r, word_append f l r |>.symm⟩

private lemma fuse_letters (a b : Σ i, F i)
    (h : a.1 = b.1 ∨ a.2 ∈ (f a.1).range) :
    ∃ d : Σ i, F i,
      PushoutI.of (φ := f) a.1 a.2 * PushoutI.of b.1 b.2 = PushoutI.of d.1 d.2 := by
  rcases a with ⟨i, a⟩
  rcases b with ⟨j, b⟩
  rcases h with h | ⟨c, hc⟩
  · change i = j at h
    subst j
    exact ⟨⟨i, a * b⟩, (map_mul _ _ _).symm⟩
  · change f i c = a at hc
    subst a
    refine ⟨⟨j, f j c * b⟩, ?_⟩
    rw [map_mul, PushoutI.of_apply_eq_base, PushoutI.of_apply_eq_base]

private lemma cyclic_word_infinite (hf : ∀ i, Function.Injective (f i))
    (a : Σ i, F i) (r : List (Σ i, F i))
    (hc : ((a :: r) ++ [a]).IsChain fun b c => b.1 ≠ c.1)
    (hr : ∀ b ∈ a :: r, b.2 ∉ (f b.1).range) :
    ¬ IsOfFinOrder (word f (a :: r)) := by
  intro h
  obtain ⟨n, hn, hp⟩ := h.exists_pow_eq_one
  have powers (k : ℕ) : ∃ s : List (Σ i, F i),
      ((a :: s) ++ [a]).IsChain (fun b c => b.1 ≠ c.1) ∧
      (∀ b ∈ a :: s, b.2 ∉ (f b.1).range) ∧
      word f (a :: s) = word f (a :: r) ^ (k + 1) := by
    induction k with
    | zero => exact ⟨r, hc, hr, by simp⟩
    | succ k ih =>
      obtain ⟨s, hs, hsr, hsw⟩ := ih
      refine ⟨s ++ a :: r, ?_, ?_, ?_⟩
      · simpa [List.append_assoc] using
          (List.isChain_split.mpr ⟨hs, hc⟩ :
            ((a :: s) ++ a :: (r ++ [a])).IsChain (fun b c => b.1 ≠ c.1))
      · change ∀ b ∈ (a :: s) ++ (a :: r), _
        intro b hb
        exact (List.mem_append.mp hb).elim (hsr b) (hr b)
      · change word f ((a :: s) ++ (a :: r)) = _
        rw [word_append, hsw, ← pow_succ]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨s, hs, hsr, hsw⟩ := powers k
  let w : CoprodI.Word F :=
    ⟨a :: s, fun b hb he => hsr b hb (he ▸ (f b.1).range.one_mem),
      (List.isChain_append.mp hs).1⟩
  have hw : (PushoutI.ofCoprodI w.prod : PushoutI f) = word f (a :: s) := by
    simp [CoprodI.Word.prod, map_list_prod, List.map_map, w, word, Function.comp_def]
  have hempty := PushoutI.Reduced.eq_empty_of_mem_range hf
    (show PushoutI.Reduced f w from hsr)
    (by rw [hw, hsw, hp]; exact (PushoutI.base f).range.one_mem)
  exact List.cons_ne_nil _ _ (congrArg CoprodI.Word.toList hempty)

-- A shortest word among the conjugates of a finite-order element is either a
-- single letter or cyclically reduced. In the latter case its powers survive.
private lemma pushout_torsionFree [Nonempty ι] [∀ i, IsMulTorsionFree (F i)]
    (hf : ∀ i, Function.Injective (f i)) : IsMulTorsionFree (PushoutI f) := by
  classical
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx hfin
  let P (n : ℕ) := ∃ l : List (Σ i, F i), l.length = n ∧
    ∃ c : PushoutI f, MulAut.conj c x = word f l
  have hex : ∃ n, P n := by
    obtain ⟨l, hl⟩ := word_exists f x
    exact ⟨l.length, l, rfl, 1, by simpa using hl⟩
  obtain ⟨l, hl, c, hc⟩ := Nat.find_spec hex
  have hword : IsOfFinOrder (word f l) :=
    hc ▸ (MulAut.conj c).toMonoidHom.isOfFinOrder hfin
  have hne : word f l ≠ 1 := by
    rw [← hc, ← map_one (MulAut.conj c)]
    exact fun h => hx ((MulAut.conj c).injective h)
  have hmin (u v : List (Σ i, F i)) (a b : Σ i, F i)
      (he : l = u ++ a :: b :: v)
      (hfuse : a.1 = b.1 ∨ a.2 ∈ (f a.1).range) : False := by
    obtain ⟨d, hd⟩ := fuse_letters f a b hfuse
    have hv : word f (u ++ d :: v) = word f l := by
      rw [he, word_append, word_append]
      simp only [word, List.map_cons, List.prod_cons, ← mul_assoc, hd]
    have hle := Nat.find_min' hex
      (show P (u ++ d :: v).length from ⟨_, rfl, c, hc.trans hv.symm⟩)
    rw [← hl, he] at hle
    simp at hle
  have hrotate (v : List (Σ i, F i)) (a b : Σ i, F i)
      (he : l = (b :: v) ++ [a])
      (h : a.1 = b.1 ∨ a.2 ∈ (f a.1).range) : False := by
    obtain ⟨d, hd⟩ := fuse_letters f a b h
    have hv : MulAut.conj (PushoutI.of a.1 a.2 * c) x = word f (d :: v) := by
      have hw : MulAut.conj (PushoutI.of a.1 a.2 * c) x =
          PushoutI.of a.1 a.2 * word f l * (PushoutI.of a.1 a.2)⁻¹ := by
        rw [← hc]
        simp only [MulAut.conj_apply, mul_inv_rev]
        group
      rw [hw, he, word_append]
      change PushoutI.of a.1 a.2 *
        ((PushoutI.of b.1 b.2 * word f v) * (PushoutI.of a.1 a.2 * 1)) *
        (PushoutI.of a.1 a.2)⁻¹ = PushoutI.of d.1 d.2 * word f v
      rw [← hd]
      group
    have hle := Nat.find_min' hex (show P (d :: v).length from ⟨_, rfl, _, hv⟩)
    rw [← hl, he] at hle
    simp at hle
  cases l with
  | nil => exact hne (by simp [word])
  | cons a r =>
    cases r with
    | nil =>
      have hf' : IsOfFinOrder (PushoutI.of a.1 a.2 : PushoutI f) := by
        simpa [word] using hword
      have ha := (isOfFinOrder_iff_eq_one a.2).mp
        ((PushoutI.of_injective hf a.1).isOfFinOrder_iff.mp hf')
      exact hne (by simp [word, ha])
    | cons b r =>
      obtain ⟨v, d, ht⟩ := (b :: r).eq_nil_or_concat'.resolve_left (List.cons_ne_nil _ _)
      have htail : a :: b :: r = (a :: v) ++ [d] := congrArg (a :: ·) ht
      have hchain : (a :: b :: r).IsChain (fun p q => p.1 ≠ q.1) :=
        List.isChain_iff_forall_rel_of_append_cons_cons.mpr
          fun {_ _ u w} he hh => hmin u w _ _ he (.inl hh)
      have hout : ∀ p ∈ a :: b :: r, p.2 ∉ (f p.1).range := by
        intro p hp hh
        obtain ⟨u, w, he, _⟩ := List.eq_append_cons_of_mem hp
        cases w with
        | cons q w => exact hmin u w p q he (.inr hh)
        | nil =>
          have hpd : p = d := by
            exact List.cons.inj (List.append_inj_right' (he.symm.trans htail) rfl) |>.1
          subst p
          exact hrotate v d a htail (.inr hh)
      have hwrap : ((a :: b :: r) ++ [a]).IsChain (fun p q => p.1 ≠ q.1) := by
        rw [htail, List.append_assoc]
        exact List.isChain_cons_split.mpr
          ⟨by simpa only [← List.cons_append] using (htail ▸ hchain :
              ((a :: v) ++ [d]).IsChain (fun p q => p.1 ≠ q.1)),
            List.isChain_pair.mpr (fun h => hrotate v d a htail (.inl h))⟩
      exact cyclic_word_infinite f hf a (b :: r) hwrap hout hword

end Pushout

private abbrev Z := Multiplicative ℤ

private def inversion : MulAut Z where
  toFun := Inv.inv
  invFun := Inv.inv
  left_inv := inv_inv
  right_inv := inv_inv
  map_mul' a b := mul_inv a b

private def flip := zpowersHom (MulAut Z) inversion

private abbrev Klein := SemidirectProduct Z Z flip

private def translation : Klein := SemidirectProduct.inl (Multiplicative.ofAdd 1)

private def glide : Klein := SemidirectProduct.inr (Multiplicative.ofAdd 1)

private lemma flip_even (m : ℤ) : flip (Multiplicative.ofAdd (2 * m)) = 1 := by
  change inversion ^ (2 * m) = 1
  have h : inversion ^ (2 : ℤ) = 1 := by
    ext g
    change (g⁻¹)⁻¹ = g
    exact inv_inv g
  rw [zpow_mul, h, one_zpow]

private lemma klein_torsionFree : IsMulTorsionFree Klein := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx hf
  have hr : x.right = 1 :=
    (isOfFinOrder_iff_eq_one _).mp (SemidirectProduct.rightHom.isOfFinOrder hf)
  have he : SemidirectProduct.inl x.left = x := by
    ext
    · rfl
    · exact hr.symm
  have ht : IsOfFinOrder x.left :=
    SemidirectProduct.inl_injective.isOfFinOrder_iff.mp (he.symm ▸ hf)
  exact hx (by rw [← he, (isOfFinOrder_iff_eq_one _).mp ht, map_one])

-- The even powers of the glide and all translations form an embedded copy of ℤ × ℤ.
private def plane : Z × Z →* Klein where
  toFun a := ⟨a.2, Multiplicative.ofAdd (2 * Multiplicative.toAdd a.1)⟩
  map_one' := by ext <;> rfl
  map_mul' a b := by
    apply SemidirectProduct.ext
    · simp [flip_even]
    · change Multiplicative.ofAdd (2 * (a.1.toAdd + b.1.toAdd)) =
        Multiplicative.ofAdd (2 * a.1.toAdd + 2 * b.1.toAdd)
      rw [mul_add]

private lemma plane_injective : Function.Injective plane := by
  intro a b h
  apply Prod.ext
  · have he := congrArg (fun x : Klein => x.right.toAdd) h
    change 2 * a.1.toAdd = 2 * b.1.toAdd at he
    exact congrArg Multiplicative.ofAdd (by omega : a.1.toAdd = b.1.toAdd)
  · exact congrArg SemidirectProduct.left h

private lemma glide_square :
    glide ^ 2 = plane (Multiplicative.ofAdd 1, 1) := by
  ext <;> rfl

private lemma translated_glide_square :
    (translation * glide) ^ 2 = plane (Multiplicative.ofAdd 1, 1) := by
  ext <;> rfl

private lemma klein_noncommute : translation * glide ≠ glide * translation := by
  intro h
  have he := congrArg (fun x : Klein => x.left.toAdd) h
  change (1 : ℤ) = -1 at he
  omega

private structure Stage where
  carrier : Type
  group : Group carrier
  torsionFree : IsMulTorsionFree carrier

attribute [instance] Stage.group Stage.torsionFree

private structure Extension (S : Stage) where
  target : Stage
  incl : S.carrier →* target.carrier
  injective : Function.Injective incl

private def Extension.comp {S : Stage} (e : Extension S) (d : Extension e.target) :
    Extension S :=
  ⟨d.target, d.incl.comp e.incl, d.injective.comp e.injective⟩

private def Extension.refl (S : Stage) : Extension S :=
  ⟨S, MonoidHom.id _, Function.injective_id⟩

private abbrev factors (S : Stage) :
    Bool → Type
  | false => S.carrier
  | true => Klein

private instance (S : Stage) (i : Bool) : Group (factors S i) := by
  cases i
  · exact S.group
  · exact inferInstanceAs (Group Klein)

private instance (S : Stage) (i : Bool) :
    IsMulTorsionFree (factors S i) := by
  cases i
  · exact S.torsionFree
  · exact klein_torsionFree

private def factorMaps {S : Stage} {x y : S.carrier} (h : Commute x y) :
    ∀ i, Z × Z →* factors S i
  | false =>
    { toFun := fun a => x ^ a.1.toAdd * y ^ a.2.toAdd
      map_one' := by simp
      map_mul' := fun a b => by
        change x ^ (a.1.toAdd + b.1.toAdd) * y ^ (a.2.toAdd + b.2.toAdd) = _
        rw [zpow_add, zpow_add]
        change _ = (x ^ a.1.toAdd * y ^ a.2.toAdd) * (x ^ b.1.toAdd * y ^ b.2.toAdd)
        simpa only [mul_assoc] using
          congrArg (fun t => x ^ a.1.toAdd * (t * y ^ b.2.toAdd))
            ((h.zpow_zpow b.1.toAdd a.2.toAdd).eq) }
  | true => plane

private noncomputable def attach {S : Stage} {x y : S.carrier} (h : Commute x y)
    (hi : Function.Injective (factorMaps h false)) : Extension S := by
  have hf : ∀ i, Function.Injective (factorMaps h i) := fun i => by
    cases i
    · exact hi
    · exact plane_injective
  exact ⟨⟨PushoutI (factorMaps h), inferInstance, pushout_torsionFree _ hf⟩,
    PushoutI.of (φ := factorMaps h) false, PushoutI.of_injective hf false⟩

private def SquareLink {G : Type} [Group G] (x y : G) : Prop :=
  ∃ a b : G, a ^ 2 = x ∧ b ^ 2 = x ∧ y = b * a⁻¹

private lemma SquareLink.map {G K : Type} [Group G] [Group K] {x y : G}
    (h : SquareLink x y) (f : G →* K) : SquareLink (f x) (f y) := by
  obtain ⟨a, b, ha, hb, hy⟩ := h
  exact ⟨f a, f b, by rw [← map_pow, ha], by rw [← map_pow, hb],
    by rw [hy, map_mul, map_inv]⟩

private lemma SquareLink.mem {G : Type} [Group G] {x y : G} {H : Subgroup G}
    (h : SquareLink x y) (hH : IsIsolated H) (hx : x ∈ H) : y ∈ H := by
  obtain ⟨a, b, ha, hb, hy⟩ := h
  rw [hy]
  exact H.mul_mem (hH b 2 (by decide) (hb ▸ hx))
    (H.inv_mem (hH a 2 (by decide) (ha ▸ hx)))

private lemma attach_links {S : Stage} {x y : S.carrier} (h : Commute x y)
    (hi : Function.Injective (factorMaps h false)) :
    SquareLink ((attach h hi).incl x) ((attach h hi).incl y) := by
  let j : Klein →* PushoutI (factorMaps h) := PushoutI.of (φ := factorMaps h) true
  have hx : j (plane (Multiplicative.ofAdd 1, 1)) = (attach h hi).incl x := by
    change PushoutI.of (φ := factorMaps h) true (factorMaps h true (Multiplicative.ofAdd 1, 1)) =
      PushoutI.of false x
    rw [PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base (factorMaps h) false]
    simp [factorMaps]
  have hy : j translation = (attach h hi).incl y := by
    change PushoutI.of (φ := factorMaps h) true (factorMaps h true (1, Multiplicative.ofAdd 1)) =
      PushoutI.of false y
    rw [PushoutI.of_apply_eq_base, ← PushoutI.of_apply_eq_base (factorMaps h) false]
    simp [factorMaps]
  refine ⟨j glide, j (translation * glide), ?_, ?_, ?_⟩
  · exact (map_pow j glide 2).symm.trans ((congrArg j glide_square).trans hx)
  · exact (map_pow j (translation * glide) 2).symm.trans
      ((congrArg j translated_glide_square).trans hx)
  · have hj : j translation = j (translation * glide) * (j glide)⁻¹ := by
      rw [map_mul j, mul_inv_cancel_right]
    exact hy.symm.trans hj

private def productStage (S : Stage) : Stage :=
  ⟨S.carrier × Z, inferInstance, inferInstance⟩

private def productExtension (S : Stage) : Extension S :=
  ⟨productStage S, MonoidHom.inl _ _, fun _ _ h => congrArg Prod.fst h⟩

private def bridge (S : Stage) : (productExtension S).target.carrier :=
  (1, Multiplicative.ofAdd 1)

private lemma bridge_commutes (S : Stage) (x : S.carrier) :
    Commute ((productExtension S).incl x) (bridge S) := by
  change (x * 1, (1 : Z) * Multiplicative.ofAdd 1) =
    (1 * x, Multiplicative.ofAdd 1 * (1 : Z))
  simp

private lemma bridge_independent (S : Stage) {x : S.carrier} (hx : x ≠ 1) :
    Function.Injective (factorMaps (bridge_commutes S x) false) := by
  intro a b h
  change ((x, (1 : Z)) : S.carrier × Z) ^ a.1.toAdd * (1, Multiplicative.ofAdd 1) ^ a.2.toAdd =
    (x, 1) ^ b.1.toAdd * (1, Multiplicative.ofAdd 1) ^ b.2.toAdd at h
  have h₁ : x ^ a.1.toAdd = x ^ b.1.toAdd := by
    simpa using congrArg Prod.fst h
  have h₂ : a.2 = b.2 := by
    simpa using congrArg Prod.snd h
  exact Prod.ext (congrArg Multiplicative.ofAdd
    (IsMulTorsionFree.zpow_right_injective hx h₁)) h₂

private lemma attach_second_independent (S : Stage) {x y : S.carrier} (hx : x ≠ 1)
    (hy : y ≠ 1) :
    let e := attach (bridge_commutes S x) (bridge_independent S hx)
    Function.Injective
      (factorMaps ((bridge_commutes S y).symm.map e.incl) false) := by
  dsimp only
  let e := attach (bridge_commutes S x) (bridge_independent S hx)
  intro a b h
  change e.incl (bridge S) ^ a.1.toAdd * e.incl ((productExtension S).incl y) ^ a.2.toAdd =
    e.incl (bridge S) ^ b.1.toAdd * e.incl ((productExtension S).incl y) ^ b.2.toAdd at h
  simp only [← map_zpow e.incl, ← map_mul e.incl] at h
  have he := e.injective h
  have hab : (a.2, a.1) = (b.2, b.1) := bridge_independent S hy (by
    change ((productExtension S).incl y) ^ a.2.toAdd * (bridge S) ^ a.1.toAdd =
      ((productExtension S).incl y) ^ b.2.toAdd * (bridge S) ^ b.1.toAdd
    exact ((bridge_commutes S y).zpow_zpow _ _).eq.trans
      (he.trans ((bridge_commutes S y).zpow_zpow _ _).eq.symm))
  exact congrArg Prod.swap hab

-- Adjoin a common commuting element. Two successive amalgams transfer membership
-- in an isolated subgroup from x to that element and then from that element to y.
private noncomputable def pairExtension (S : Stage) {x y : S.carrier}
    (hx : x ≠ 1) (hy : y ≠ 1) : Extension S :=
  let e := attach (bridge_commutes S x) (bridge_independent S hx)
  let d := attach ((bridge_commutes S y).symm.map e.incl)
    (attach_second_independent S hx hy)
  (productExtension S).comp (e.comp d)

private lemma pairExtension_mem (S : Stage) {x y : S.carrier} (hx : x ≠ 1) (hy : y ≠ 1)
    {K : Type} [Group K] (f : (pairExtension S hx hy).target.carrier →* K)
    {H : Subgroup K} (hH : IsIsolated H)
    (h : f ((pairExtension S hx hy).incl x) ∈ H) :
    f ((pairExtension S hx hy).incl y) ∈ H := by
  let e := attach (bridge_commutes S x) (bridge_independent S hx)
  let d := attach ((bridge_commutes S y).symm.map e.incl)
    (attach_second_independent S hx hy)
  have hz := ((attach_links (bridge_commutes S x) (bridge_independent S hx)).map
    (f.comp d.incl)).mem hH h
  exact ((attach_links ((bridge_commutes S y).symm.map e.incl)
    (attach_second_independent S hx hy)).map f).mem hH hz

private abbrev PairIndex (S : Stage) :=
  Option {p : S.carrier × S.carrier // p.1 ≠ 1 ∧ p.2 ≠ 1}

private noncomputable def pairAt (S : Stage) : PairIndex S → Extension S
  | none => Extension.refl S
  | some p => pairExtension S p.2.1 p.2.2

-- Amalgamate the extensions for all pairs over the original group.
private noncomputable def nextExtension (S : Stage) : Extension S := by
  let f (p : PairIndex S) := (pairAt S p).incl
  have hf : ∀ p, Function.Injective (f p) := fun p => (pairAt S p).injective
  exact ⟨⟨PushoutI f, inferInstance, pushout_torsionFree f hf⟩,
    PushoutI.base f, PushoutI.base_injective hf⟩

private lemma nextExtension_mem (S : Stage) {x y : S.carrier} (hx : x ≠ 1) (hy : y ≠ 1)
    {K : Type} [Group K] (f : (nextExtension S).target.carrier →* K)
    {H : Subgroup K} (hH : IsIsolated H)
    (h : f ((nextExtension S).incl x) ∈ H) :
    f ((nextExtension S).incl y) ∈ H := by
  let g (p : PairIndex S) := (pairAt S p).incl
  let p : PairIndex S := some ⟨(x, y), hx, hy⟩
  let j := f.comp (PushoutI.of (φ := g) p)
  have step_eq (a : S.carrier) : j ((pairExtension S hx hy).incl a) =
      f ((nextExtension S).incl a) :=
    congrArg f (PushoutI.of_apply_eq_base g p a)
  rw [← step_eq]
  exact pairExtension_mem S hx hy j hH ((step_eq x).symm ▸ h)

private noncomputable def stage : ℕ → Stage
  | 0 => ⟨Klein, inferInstance, klein_torsionFree⟩
  | n + 1 => (nextExtension (stage n)).target

private abbrev Carrier (n : ℕ) := (stage n).carrier

private noncomputable def step (n : ℕ) : Carrier n →* Carrier (n + 1) :=
  (nextExtension (stage n)).incl

private noncomputable def transition (i j : ℕ) (h : i ≤ j) : Carrier i →* Carrier j :=
  Nat.leRecOn h (fun {n} f => (step n).comp f) (MonoidHom.id _)

private lemma transition_self (i : ℕ) : transition i i le_rfl = MonoidHom.id _ :=
  Nat.leRecOn_self _

private lemma transition_succ {i j : ℕ} (h : i ≤ j) :
    transition i (j + 1) (Nat.le_succ_of_le h) =
      (step j).comp (transition i j h) :=
  Nat.leRecOn_succ h _

private instance : DirectedSystem Carrier (transition · · ·) where
  map_self i x := by rw [transition_self]; rfl
  map_map k j i hij hjk x := by
    induction k, hjk using Nat.le_induction with
    | base => rw [transition_self]; rfl
    | succ k hk ih =>
      rw [transition_succ hk, transition_succ (hij.trans hk), MonoidHom.comp_apply,
        MonoidHom.comp_apply, ih]

private lemma transition_injective (i j : ℕ) (h : i ≤ j) :
    Function.Injective (transition i j h) := by
  induction j, h using Nat.le_induction with
  | base => rw [transition_self]; exact Function.injective_id
  | succ j hj ih => rw [transition_succ hj]; exact (nextExtension (stage j)).injective.comp ih

private abbrev Limit := DirectLimit Carrier transition

private noncomputable def incl (i : ℕ) : Carrier i →* Limit where
  toFun x := ⟦⟨i, x⟩⟧
  map_one' := (DirectLimit.one_def i).symm
  map_mul' _ _ := (DirectLimit.mul_def i _ _).symm

private lemma incl_injective (i : ℕ) : Function.Injective (incl i) :=
  DirectLimit.mk_injective transition transition_injective i

private lemma incl_transition {i j : ℕ} (h : i ≤ j) (x : Carrier i) :
    incl j (transition i j h x) = incl i x :=
  DirectLimit.mk_apply (f := transition) i j x h

private lemma incl_next (i : ℕ) (x : Carrier i) :
    incl (i + 1) ((nextExtension (stage i)).incl x) = incl i x := by
  have h := incl_transition (Nat.le_succ i) x
  rw [transition_succ (le_refl i), transition_self, MonoidHom.comp_apply,
    MonoidHom.id_apply] at h
  exact h

private lemma limit_torsionFree : IsMulTorsionFree Limit := by
  apply IsMulTorsionFree.of_not_isOfFinOrder
  intro x hx hf
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk transition x
  change incl i a ≠ 1 at hx
  exact hx (by rw [(isOfFinOrder_iff_eq_one a).mp
    ((incl_injective i).isOfFinOrder_iff.mp hf), map_one])

private lemma limit_dense : IsDense Limit := by
  intro H hH
  by_cases hbot : H = ⊥
  · exact Or.inl hbot
  right
  obtain ⟨x, hxH, hx⟩ : ∃ x : Limit, x ∈ H ∧ x ≠ 1 := by
    by_contra! h
    exact hbot (le_bot_iff.mp (fun x hx => Subgroup.mem_bot.mpr (h x hx)))
  apply (H.eq_top_iff').mpr
  intro y
  by_cases hy : y = 1
  · exact hy ▸ H.one_mem
  obtain ⟨i, a, rfl⟩ := DirectLimit.exists_eq_mk transition x
  obtain ⟨j, b, rfl⟩ := DirectLimit.exists_eq_mk transition y
  change incl i a ≠ 1 at hx
  change incl j b ≠ 1 at hy
  change incl i a ∈ H at hxH
  change incl j b ∈ H
  let n := max i j
  let u := transition i n (le_max_left i j) a
  let v := transition j n (le_max_right i j) b
  have hu : incl n u = incl i a := incl_transition _ _
  have hv : incl n v = incl j b := incl_transition _ _
  have hu' : u ≠ 1 := by intro he; exact hx (by rw [← hu, he, map_one])
  have hv' : v ≠ 1 := by intro he; exact hy (by rw [← hv, he, map_one])
  rw [← hv, ← incl_next n v]
  exact nextExtension_mem (stage n) hu' hv' (incl (n + 1)) hH
    ((incl_next n u).symm ▸ (hu.symm ▸ hxH))

private lemma limit_not_locallyCyclic : ¬ IsLocallyCyclic Limit := by
  classical
  intro h
  let a := incl 0 translation
  let b := incl 0 glide
  let C := Subgroup.closure (({a, b} : Finset Limit) : Set Limit)
  have : IsCyclic C := h {a, b}
  let a' : C := ⟨a, Subgroup.subset_closure (by simp)⟩
  let b' : C := ⟨b, Subgroup.subset_closure (by simp)⟩
  have hab : a * b = b * a := congrArg Subtype.val (IsMulCommutative.is_comm.comm a' b')
  apply klein_noncommute
  apply incl_injective 0
  exact (map_mul (incl 0) translation glide).trans
    (hab.trans (map_mul (incl 0) glide translation).symm)

end Helpers

/--
Resolved true: the Kourovka Archive answers 1.63(a) "Yes, such groups do exist", citing Adian
(1971). Source: E. I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The
Kourovka Notebook, 21st issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 1.63
(P. G. Kontorovich) (not read; unverified); resolution: S. I. Adian, On some torsion-free groups, Math. USSR-Izv. 5 (1971),
475-484, Kourovka Archive, Problem 1.63 (a) Yes, such groups do exist; (b) Not necessarily.
-/
public theorem existsDenseTorsionFreeNotLocallyCyclic_holds :
    existsDenseTorsionFreeNotLocallyCyclic
    := by
  exact ⟨Limit, inferInstance, limit_torsionFree, limit_dense, limit_not_locallyCyclic⟩

end MathlibExt.GroupTheory.DenseTorsionFreeGroupsKourovka1Problem63Wanted
