/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.GroupTheory.OrderOfElement
public import MathlibExt.GroupTheory.MixedMonsterSecondKind
import Mathlib.Basic.Finite.Sum
import Mathlib.GroupTheory.CosetCover
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.GroupTheory.PushoutI
import Mathlib.Tactic.Group

/-!
# Torsion-free monsters of the second kind

A group is a monster of the second kind (V. P. Shunkov) when it has an element of order greater
than `2` (infinite order included) and, for every such element `a` and every proper subgroup `H`,
infinitely many conjugates `c = g⁻¹ a g` with `g ∉ H` satisfy `⟨a, c⟩ = G`. This module defines
`existsTorsionFreeMonsterSecondKind`, the statement that some torsion-free group is a monster of the
second kind, and proves it.

## Main results

* `existsTorsionFreeMonsterSecondKind_holds`: there is a torsion-free monster of the second kind.

## The construction

The group is an amalgamated product of two copies of the free group `F` of rank two. The
amalgamated subgroup is the union of an increasing sequence of finitely generated subgroups that
have infinite index in both copies.

* For a finitely generated subgroup `C` of infinite index in `F`, every cylinder in the tree of
  `F` contains a subcylinder moved off itself by every nontrivial element of `C` (`ev_sub`). The
  ping-pong lemma then gives families in `F` that are freely independent of `C` and lie in
  prescribed conjugates (`exists_family`, `exists_pair_family`).
* A pair made of one free element from each copy may be added to the amalgamated subgroup. Every
  nonidentity word in the two copies is conjugate to a nontrivial element of one copy or to a word
  without letters in the amalgamated subgroups (`exists_normalForm`). In each case suitable new
  pairs make two conjugates of the word generate a subgroup that contains a free element of each
  copy (`start_left`, `start_right`, `start_mixed`), and when the enlarged left subgroup still has
  infinite index, further pairs put one prescribed element from each copy into that subgroup
  (`absorb`).
* Treating all words one after the other gives an amalgamated product in which every nontrivial
  element `a` generates the group together with one of its conjugates `c` (`exists_limit`). The
  group is torsion-free, since it is an amalgamated product of torsion-free groups
  (`am_torsionFree`), and the conjugates `aⁿ c a⁻ⁿ` are pairwise distinct and generate it together
  with `a` (`monster_of_conjugates`).

## References

* A. Yu. Olshanskii, The geometry of defining relations in groups, Kluwer, Dordrecht, 1991, for the
  existence of such groups. The proof here is self-contained and does not follow the book.
* Problem statement adapted from UnsolvedMath record UM-00700406 (`KOU-6.64`), dataset
  ulamai/UnsolvedMath v1.8.0, CC BY 4.0. The source of the problem is given in the docstring of
  `existsTorsionFreeMonsterSecondKind_holds`.
-/

namespace MathlibExt.GroupTheory.MonsterSecondKindExistenceKourovka6Problem64Wanted

open FreeGroup
open scoped Pointwise

/-! ### Words and cylinders in the free group of rank two

Elements are reduced words. The cylinder of `r` is the set of words with prefix `r`; the property
`Ev P` says that every cylinder contains a cylinder all of whose subcylinders satisfy `P`. -/

/-- The free group of rank two. -/
private abbrev F := FreeGroup Bool

/-- A letter: a generator or its inverse. -/
private abbrev Lt := Bool × Bool

/-- The element given by one letter. -/
private def lt (x : Lt) : F := FreeGroup.mk [x]

/-- The reduced word `r` is a prefix of the reduced word `g`. -/
private def Pre (r g : F) : Prop := r.toWord <+: g.toWord

/-- The letter `x` does not cancel against the last letter of `g`. -/
private def NC (g : F) (x : Lt) : Prop := ∀ y ∈ g.toWord.getLast?, y.1 = x.1 → y.2 = x.2

private lemma Pre.refl (g : F) : Pre g g := List.prefix_rfl

private lemma Pre.trans {a b c : F} (h : Pre a b) (h' : Pre b c) : Pre a c :=
    List.IsPrefix.trans h h'

private lemma one_pre (g : F) : Pre 1 g := by simp [Pre]

private lemma toWord_lt (x : Lt) : (lt x).toWord = [x] := by simp [lt]

/-- If the last letter of `g` and the first letter of `h` do not cancel, the word of `g * h` is the
concatenation of the words. -/
private lemma word_mul {g h : F}
    (H : ∀ y ∈ g.toWord.getLast?, ∀ x ∈ h.toWord.head?, y.1 = x.1 → y.2 = x.2) :
    (g * h).toWord = g.toWord ++ h.toWord := by
  rw [toWord_mul, IsReduced.reduce_eq]
  exact List.isChain_append.mpr ⟨isReduced_toWord, isReduced_toWord, H⟩

private lemma word_snoc {g : F} {x : Lt} (h : NC g x) : (g * lt x).toWord = g.toWord ++ [x] := by
  rw [word_mul, toWord_lt]
  rw [toWord_lt]
  intro y hy z hz
  obtain rfl : x = z := by simpa using hz
  exact h y hy

/-- Some letter different from `z` cancels neither against `g` nor against `h`. -/
private lemma exists_nc (g h : F) (z : Lt) : ∃ x, NC g x ∧ NC h x ∧ x ≠ z := by
  have key : ∀ a b z : Lt, ∃ x : Lt, x ≠ a ∧ x ≠ b ∧ x ≠ z := by decide
  have bad : ∀ g : F, ∃ a : Lt, ∀ x, x ≠ a → NC g x := by
    intro g
    rcases hg : g.toWord.getLast? with _ | y
    · exact ⟨default, fun x _ y hy => by simp [hg] at hy⟩
    · refine ⟨(y.1, !y.2), fun x hx w hw h => ?_⟩
      obtain rfl : y = w := by simpa [hg] using hw
      by_contra hc
      exact hx (Prod.ext h.symm (by cases h1 : y.2 <;> cases h2 : x.2 <;> simp_all))
  obtain ⟨a, ha⟩ := bad g
  obtain ⟨b, hb⟩ := bad h
  obtain ⟨x, h1, h2, h3⟩ := key a b z
  exact ⟨x, ha x h1, hb x h2, h3⟩

private lemma pre_snoc {g : F} {x : Lt} (h : NC g x) : Pre g (g * lt x) := by
  rw [Pre, word_snoc h]; exact List.prefix_append _ _

private lemma Pre.decomp {r g : F} (h : Pre r g) :
    g.toWord = r.toWord ++ (r⁻¹ * g).toWord := by
  obtain ⟨t, ht⟩ := h
  have hr : IsReduced t :=
    (isReduced_toWord (x := g)).infix ⟨r.toWord, [], by rw [List.append_nil, ht]⟩
  have hg : g = r * FreeGroup.mk t := by
    rw [← mk_toWord (x := g), ← ht, ← mul_mk, mk_toWord]
  have : (r⁻¹ * g) = FreeGroup.mk t := by rw [hg]; group
  rw [this, toWord_mk, hr.reduce_eq, ht]

/-- If the letter `x` cancels against `g`, then `g * lt x` is a prefix of `g`. -/
private lemma pre_of_not_nc {g : F} {x : Lt} (h : ¬ NC g x) : Pre (g * lt x) g := by
  simp only [NC, not_forall] at h
  obtain ⟨y, hy, h1, h2⟩ := h
  obtain ⟨L, hL⟩ := List.getLast?_eq_some_iff.mp hy
  have hr : IsReduced L := (isReduced_toWord (x := g)).infix ⟨[], [y], by simp [hL]⟩
  have : g * lt x = FreeGroup.mk L := by
    rw [← mk_toWord (x := g), hL, lt, mul_mk]
    have e : x = (y.1, !y.2) := by
      refine Prod.ext h1.symm ?_
      cases h3 : y.2 <;> cases h4 : x.2 <;> simp_all
    rw [e, List.append_assoc]
    have : (FreeGroup.mk _ : F) = FreeGroup.mk _ :=
      Quot.sound (Red.Step.not (L₁ := L) (L₂ := []) (x := y.1) (b := y.2))
    simpa using this
  rw [Pre, this, toWord_mk, hr.reduce_eq, hL]
  exact List.prefix_append _ _

/-- Left multiplication by `d` maps the cylinder of `g * lt x` into the cylinder of `d * g * lt x`
when `x` cancels neither against `g` nor against `d * g`. -/
private lemma pre_translate {d g u : F} {x : Lt} (h1 : NC g x) (h2 : NC (d * g) x)
    (hu : Pre (g * lt x) u) : Pre (d * g * lt x) (d * u) := by
  have e := hu.decomp
  set t := (g * lt x)⁻¹ * u with ht
  have hu' : d * u = (d * g * lt x) * t := by rw [ht]; group
  rw [Pre, hu', word_mul (g := d * g * lt x) (h := t)]
  · exact List.prefix_append _ _
  · rw [word_snoc h2]
    intro y hy z hz
    have hred : IsReduced u.toWord := isReduced_toWord
    rw [e, word_snoc h1] at hred
    have := (List.isChain_append.mp hred).2.2
    apply this y _ z hz
    simpa using hy

private lemma prefix_append_cases {α : Type*} {p a b : List α} (h : p <+: a ++ b) :
    p <+: a ∨ ∃ q, p = a ++ q ∧ q <+: b := by
  rcases List.prefix_or_prefix_of_prefix h (List.prefix_append a b) with h' | ⟨q, rfl⟩
  · exact .inl h'
  · exact .inr ⟨q, rfl, (List.prefix_append_right_inj _).mp h⟩

private lemma pre_total {a b g : F} (ha : Pre a g) (hb : Pre b g) : Pre a b ∨ Pre b a :=
  List.prefix_or_prefix_of_prefix ha hb

private lemma pre_snoc_iff {g a : F} {x : Lt} (h : NC g x) (ha : Pre a (g * lt x)) :
    Pre a g ∨ a = g * lt x := by
  rw [Pre, word_snoc h, List.prefix_concat_iff, ← word_snoc h] at ha
  rcases ha with e | e
  · exact .inr (toWord_injective e)
  · exact .inl e

/-- Every cylinder contains a cylinder all of whose subcylinders satisfy `P`. -/
private def Ev (P : F → Prop) : Prop := ∀ r, ∃ r', Pre r r' ∧ ∀ u, Pre r' u → P u

private lemma Ev.and {P Q : F → Prop} (h : Ev P) (h' : Ev Q) : Ev fun r => P r ∧ Q r := by
  intro r
  obtain ⟨a, ha, ha'⟩ := h r
  obtain ⟨b, hb, hb'⟩ := h' a
  exact ⟨b, ha.trans hb, fun u hu => ⟨ha' u (hb.trans hu), hb' u hu⟩⟩

private lemma Ev.mono {P Q : F → Prop} (h : Ev P) (H : ∀ r, P r → Q r) : Ev Q := by
  intro r
  obtain ⟨a, ha, ha'⟩ := h r
  exact ⟨a, ha, fun u hu => H u (ha' u hu)⟩

private lemma Ev.all {ι : Type*} [Finite ι] {P : ι → F → Prop} (h : ∀ i, Ev (P i)) :
    Ev fun r => ∀ i, P i r := by
  classical
  cases nonempty_fintype ι
  suffices ∀ s : Finset ι, Ev fun r => ∀ i ∈ s, P i r from
    (this Finset.univ).mono fun r hr i => hr i (Finset.mem_univ i)
  intro s
  induction s using Finset.induction_on with
  | empty => exact fun r => ⟨r, .refl r, by simp⟩
  | insert a s _ ih =>
    exact ((h a).and ih).mono fun r hr i hi => by
      rcases Finset.mem_insert.mp hi with rfl | hi
      · exact hr.1
      · exact hr.2 i hi

private lemma ev_of_exists {P : F → Prop} (h : ∀ r, ∃ r', Pre r r' ∧ P r')
    (H : ∀ r u, Pre r u → P r → P u) : Ev P := by
  intro r
  obtain ⟨r', h1, h2⟩ := h r
  exact ⟨r', h1, fun u hu => H _ _ hu h2⟩

/-- The element `d` moves the cylinder of `r` off itself. -/
private def Off (d r : F) : Prop := ∀ g, Pre r g → ¬ Pre r (d * g)

private lemma Off.mono {d r u : F} (h : Off d r) (hu : Pre r u) : Off d u :=
  fun g hg hg' => h g (hu.trans hg) (hu.trans hg')

/-- A nontrivial element moves small cylinders off themselves. -/
private lemma ev_off {d : F} (hd : d ≠ 1) : Ev (Off d) := by
  refine ev_of_exists (fun r => ?_) fun r u h h' => h'.mono h
  have hne : d * r ≠ r := by simpa using hd
  -- a letter such that neither one-letter extension is a prefix of the other word
  obtain ⟨z, hz⟩ : ∃ z : Lt, ∀ x, x ≠ z → NC r x → NC (d * r) x →
      ¬ Pre (r * lt x) (d * r) ∧ ¬ Pre (d * r * lt x) r := by
    have aux : ∀ a b : F, ∃ z : Lt, ∀ x, x ≠ z → NC a x → ¬ Pre (a * lt x) b := by
      intro a b
      by_cases h : ∃ x, NC a x ∧ Pre (a * lt x) b
      · obtain ⟨z, h1, h2⟩ := h
        refine ⟨z, fun x hx h3 h4 => hx ?_⟩
        rw [Pre, word_snoc h1] at h2
        rw [Pre, word_snoc h3] at h4
        have := List.prefix_of_prefix_length_le h2 h4 (by simp)
        have := this.eq_of_length (by simp)
        simpa using this.symm
      · exact ⟨default, fun x _ h1 h2 => h ⟨x, h1, h2⟩⟩
    by_cases h : ∃ x, NC r x ∧ Pre (r * lt x) (d * r)
    · obtain ⟨z, hz⟩ := aux r (d * r)
      refine ⟨z, fun x hx h1 h2 => ⟨hz x hx h1, fun h3 => ?_⟩⟩
      obtain ⟨y, hy, hy'⟩ := h
      have a := (pre_snoc hy).trans hy' |>.length_le
      have b := h3.length_le
      rw [word_snoc h2] at b
      simp at b
      omega
    · obtain ⟨z, hz⟩ := aux (d * r) r
      exact ⟨z, fun x hx h1 h2 => ⟨fun h3 => h ⟨x, h1, h3⟩, hz x hx h2⟩⟩
  obtain ⟨x, h1, h2, h3⟩ := exists_nc r (d * r) z
  obtain ⟨h4, h5⟩ := hz x h3 h1 h2
  refine ⟨r * lt x, pre_snoc h1, fun g hg hg' => ?_⟩
  have h6 := pre_translate h1 h2 hg
  rcases pre_total h6 hg' with h | h
  · rcases pre_snoc_iff h1 h with h | h
    · exact h5 h
    · exact hne (mul_right_cancel h)
  · rcases pre_snoc_iff h2 h with h | h
    · exact h4 h
    · exact hne (mul_right_cancel h).symm

/-! ### Finitely generated subgroups of infinite index -/

/-- If all prefixes of a word represent elements of `Q`, so do all prefixes of its reductions. -/
private lemma pre_red {Q : Set F} {L L' : List Lt} (h : Red L L')
    (H : ∀ p, p <+: L → FreeGroup.mk p ∈ Q) : ∀ p, p <+: L' → FreeGroup.mk p ∈ Q := by
  induction h with
  | refl => exact H
  | tail _ h ih =>
    cases h with
    | @not L₁ L₂ x b =>
      intro p hp
      rcases prefix_append_cases hp with h | ⟨q, rfl, hq⟩
      · exact ih p (h.trans (List.prefix_append _ _))
      · have := ih (L₁ ++ (x, b) :: (x, !b) :: q) (by
          rw [List.prefix_append_right_inj]
          simpa using hq)
        have e : FreeGroup.mk (L₁ ++ (x, b) :: (x, !b) :: q) = FreeGroup.mk (L₁ ++ q) :=
          Quot.sound .not
        rwa [e] at this

/-- The hull of a finitely generated subgroup `C`: a union of finitely many right cosets of `C` that
is closed under prefixes. -/
private lemma exists_hull {C : Subgroup F} (hC : C.FG) : ∃ B : Set F, B.Finite ∧ 1 ∈ B ∧
    ∀ c ∈ C, ∀ b ∈ B, ∀ g, Pre g (c * b) → ∃ c' ∈ C, ∃ b' ∈ B, g = c' * b' := by
  obtain ⟨T, rfl, hT⟩ := (Subgroup.fg_iff C).mp hC
  let T' : Set F := T ∪ T⁻¹
  have hT' : T'.Finite := hT.union hT.inv
  let B : Set F := insert 1 (⋃ t ∈ T', FreeGroup.mk '' {p | p <+: t.toWord})
  have hB : B.Finite := by
    refine (hT'.biUnion fun t _ => Set.Finite.image _ ?_).insert 1
    exact (List.finite_toSet t.toWord.inits).subset fun p hp => by simpa using hp
  let Q : Set F := {g | ∃ c' ∈ Subgroup.closure T, ∃ b' ∈ B, g = c' * b'}
  have step : ∀ c ∈ Subgroup.closure T,
      ∃ L, FreeGroup.mk L = c ∧ ∀ p, p <+: L → FreeGroup.mk p ∈ Q := by
    have mulT : ∀ c ∈ Subgroup.closure T, ∀ t ∈ T',
        (∃ L, FreeGroup.mk L = c ∧ ∀ p, p <+: L → FreeGroup.mk p ∈ Q) →
        ∃ L, FreeGroup.mk L = c * t ∧ ∀ p, p <+: L → FreeGroup.mk p ∈ Q := by
      rintro c hc t ht ⟨L, rfl, hL⟩
      refine ⟨L ++ t.toWord, by rw [← mul_mk, mk_toWord], fun p hp => ?_⟩
      rcases prefix_append_cases hp with h | ⟨q, rfl, hq⟩
      · exact hL p h
      · refine ⟨_, hc, FreeGroup.mk q, .inr ?_, by rw [mul_mk]⟩
        exact Set.mem_biUnion ht ⟨q, hq, rfl⟩
    intro c hc
    induction hc using Subgroup.closure_induction_right with
    | one => exact ⟨[], rfl, fun p hp => ⟨1, one_mem _, 1, .inl rfl, by
        rw [List.prefix_nil.mp hp]; rfl⟩⟩
    | mul_right x hx y hy ih => exact mulT x hx y (.inl hy) ih
    | mul_inv_cancel x hx y hy ih =>
      exact mulT x hx y⁻¹ (.inr (by simpa using hy)) ih
  refine ⟨B, hB, .inl rfl, ?_⟩
  intro c hc b hb g hg
  obtain ⟨L, rfl, hL⟩ := step c hc
  have main : ∀ q : List Lt, (∀ p, p <+: q → FreeGroup.mk p ∈ B) → FreeGroup.mk q = b →
      g ∈ Q := by
    intro q hq e
    have : ∀ p, p <+: L ++ q → FreeGroup.mk p ∈ Q := by
      intro p hp
      rcases prefix_append_cases hp with h | ⟨q', rfl, hq'⟩
      · exact hL p h
      · exact ⟨_, hc, _, hq q' hq', by rw [mul_mk]⟩
    have h2 := pre_red (reduce.red (L := L ++ q)) this g.toWord (by
      have : (FreeGroup.mk L * b).toWord = reduce (L ++ q) := by
        rw [← e, mul_mk, toWord_mk]
      rw [← this]; exact hg)
    rwa [mk_toWord] at h2
  rcases hb with rfl | hb
  · exact main [] (fun p hp => .inl (by rw [List.prefix_nil.mp hp]; rfl)) rfl
  · obtain ⟨t, ht, q, hq, rfl⟩ := Set.mem_iUnion₂.mp hb
    exact main q (fun p hp => .inr (Set.mem_biUnion ht ⟨p, List.IsPrefix.trans hp hq, rfl⟩)) rfl

/-- All nontrivial powers of `h` map the complement of the cylinder of `r` into the cylinder. -/
private def PP (r h : F) : Prop := ∀ n : ℤ, n ≠ 0 → ∀ g, ¬ Pre r g → Pre r (h ^ n * g)

/-- Every cylinder has an element with the ping-pong property `PP`. -/
private lemma exists_pp (r : F) : ∃ h, PP r h := by
  rcases hr : r.toWord.getLast? with _ | x
  · refine ⟨1, fun n _ g hg => (hg ?_).elim⟩
    rw [List.getLast?_eq_none_iff, toWord_eq_nil_iff] at hr
    subst hr; exact one_pre g
  let y : F := FreeGroup.of (!x.1)
  refine ⟨r * y * r⁻¹, fun n hn g hg => ?_⟩
  have e : (r * y * r⁻¹) ^ n * g = r * (y ^ n * (r⁻¹ * g)) := by rw [conj_zpow]; group
  have hy : (y ^ n).toWord = List.replicate n.natAbs (!x.1, decide (0 ≤ n)) := by
    simp only [y, toWord_of_zpow]
  have hnn : n.natAbs ≠ 0 := by simpa using hn
  have h1 : (y ^ n * (r⁻¹ * g)).toWord = (y ^ n).toWord ++ (r⁻¹ * g).toWord := by
    apply word_mul
    intro a ha b hb hab
    rw [hy, List.getLast?_replicate] at ha
    obtain rfl : (!x.1, decide (0 ≤ n)) = a := by simpa [hnn] using ha
    by_contra hc
    apply hg
    have : g = r * (r⁻¹ * g) := by group
    rw [this, Pre, word_mul]
    · exact List.prefix_append _ _
    · intro a ha b' hb' hab'
      obtain rfl : x = a := by simpa [hr] using ha
      obtain rfl : b = b' := by simpa using (Option.mem_unique hb hb')
      simp [← hab'] at hab
  rw [e, Pre, word_mul]
  · exact List.prefix_append _ _
  · intro a ha b hb hab
    obtain rfl : x = a := by simpa [hr] using ha
    rw [h1, hy] at hb
    obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hnn
    rw [hm, List.replicate_succ] at hb
    obtain rfl : (!x.1, decide (0 ≤ n)) = b := by simpa using hb
    simp at hab

/-- The nontrivial elements of a finitely generated subgroup of infinite index move small cylinders
off themselves, all at once. -/
private lemma ev_sub {C : Subgroup F} (hC : C.FG) (hi : ¬ C.FiniteIndex) :
    Ev fun r => ∀ c ∈ C, c ≠ 1 → Off c r := by
  obtain ⟨B, hB, h1B, hull⟩ := exists_hull hC
  refine ev_of_exists (fun r => ?_) fun r u h h' c hc hc1 => (h' c hc hc1).mono h
  -- leave the hull inside the cylinder of `r`
  obtain ⟨u, hu, hu'⟩ : ∃ u, Pre r u ∧ ∀ c ∈ C, ∀ b ∈ B, u ≠ c * b := by
    by_contra! hcon
    obtain ⟨h, hh⟩ := exists_pp r
    apply hi
    classical
    let s : Finset (F × Bool) := hB.toFinset ×ˢ Finset.univ
    let w : F × Bool → F := fun i => if i.2 then i.1 else h⁻¹ * i.1
    let D : F × Bool → Subgroup F := fun i => C.map (MulAut.conj i.1⁻¹ : F ≃* F).toMonoidHom
    have hD : ∀ c ∈ C, ∀ i, i.1⁻¹ * c * i.1 ∈ D i := fun c hc i =>
      ⟨c, hc, by simp⟩
    have cover : ⋃ i ∈ s, w i • (D i : Set F) = Set.univ := by
      refine Set.eq_univ_of_forall fun g => ?_
      by_cases hg : Pre r g
      · obtain ⟨c, hc, b, hb, rfl⟩ := hcon g hg
        refine Set.mem_biUnion (x := (b, true)) (by simp [s, hb]) ?_
        refine Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
        have := hD c hc (b, true)
        simpa [w, mul_assoc] using this
      · obtain ⟨c, hc, b, hb, e⟩ := hcon (h ^ (1 : ℤ) * g) (hh 1 one_ne_zero g hg)
        refine Set.mem_biUnion (x := (b, false)) (by simp [s, hb]) ?_
        refine Set.mem_smul_set_iff_inv_smul_mem.mpr ?_
        have := hD c hc (b, false)
        obtain rfl : g = h⁻¹ * (c * b) := by rw [← e]; group
        simpa [w, mul_assoc] using this
    obtain ⟨k, hk, hfin⟩ := Subgroup.exists_finiteIndex_of_leftCoset_cover cover
    refine ⟨fun h0 => hfin.index_ne_zero ?_⟩
    rw [← h0]
    exact Subgroup.index_map_equiv C (MulAut.conj k.1⁻¹)
  let Q : F → Prop := fun g => ∃ c ∈ C, ∃ b ∈ B, g = c * b
  have hQ : ∀ {g g'}, Pre g g' → Q g' → Q g := by
    rintro g _ h ⟨c, hc, b, hb, rfl⟩
    exact hull c hc b hb g h
  have hCQ : ∀ {c g}, c ∈ C → (Q (c * g) ↔ Q g) := by
    intro c g hc
    constructor
    · rintro ⟨c', hc', b, hb, e⟩
      exact ⟨c⁻¹ * c', mul_mem (inv_mem hc) hc', b, hb, by rw [mul_assoc, ← e]; group⟩
    · rintro ⟨c', hc', b, hb, rfl⟩
      exact ⟨c * c', mul_mem hc hc', b, hb, by group⟩
  have hnc : ∀ {q x}, Q q → ¬ Q (q * lt x) → NC q x := by
    intro q x h1 h2
    by_contra h3
    exact h2 (hQ (pre_of_not_nc h3) h1)
  obtain ⟨q, x, h1, h2, h3⟩ : ∃ q x, Q q ∧ ¬ Q (q * lt x) ∧ Pre (q * lt x) u := by
    have key : ∀ L : List Lt, L <+: u.toWord → ¬ Q (FreeGroup.mk L) →
        ∃ q x, Q q ∧ ¬ Q (q * lt x) ∧ Pre (q * lt x) u := by
      intro L
      induction L using List.reverseRecOn with
      | nil => exact fun _ h => (h ⟨1, one_mem _, 1, h1B, by rw [mul_one]; rfl⟩).elim
      | append_singleton L x ih =>
        intro hL h
        by_cases hq : Q (FreeGroup.mk L)
        · refine ⟨FreeGroup.mk L, x, hq, by rwa [lt, mul_mk], ?_⟩
          rw [Pre, lt, mul_mk, toWord_mk, IsReduced.reduce_eq]
          · exact hL
          · exact (isReduced_toWord (x := u)).infix hL.isInfix
        · exact ih ((List.prefix_append _ _).trans hL) hq
    exact key u.toWord List.prefix_rfl (by
      rw [mk_toWord]; rintro ⟨c, hc, b, hb, e⟩; exact hu' c hc b hb e)
  refine ⟨u, hu, fun c hc hc1 g hg hg' => hc1 ?_⟩
  have h4 : ¬ Q (c * q * lt x) := by rwa [mul_assoc, hCQ hc]
  have h5 : NC (c * q) x := hnc ((hCQ hc).mpr h1) h4
  have h6 := pre_translate (hnc h1 h2) h5 (h3.trans hg)
  have h7 : c * q = q := by
    rcases pre_total h6 (h3.trans hg') with h | h
    · rcases pre_snoc_iff (hnc h1 h2) h with h | h
      · exact (h4 (hQ h h1)).elim
      · exact mul_right_cancel h
    · rcases pre_snoc_iff h5 h with h | h
      · exact (h2 (hQ h ((hCQ hc).mpr h1))).elim
      · exact (mul_right_cancel h).symm
  simpa using h7

/-- For small cylinders, only elements `c` of `C` with `c * s = s'` move the translate by `s` of the
cylinder so that it meets the translate by `s'`. -/
private lemma ev_pair {C : Subgroup F} (hC : C.FG) (hi : ¬ C.FiniteIndex) (s s' : F) :
    Ev fun r => ∀ c ∈ C, ∀ g, Pre r g → Pre r (s'⁻¹ * c * s * g) → c * s = s' := by
  let D : Subgroup F := C.map (MulAut.conj s'⁻¹ : F ≃* F).toMonoidHom
  have hD : D.FG := haveI : IsMulFG C := hC; inferInstanceAs (IsMulFG (C.map _))
  have hDi : ¬ D.FiniteIndex := fun h => hi ⟨fun h0 => h.index_ne_zero (by
    rw [← h0]; exact Subgroup.index_map_equiv C (MulAut.conj s'⁻¹))⟩
  have hDm : ∀ c ∈ C, s'⁻¹ * c * s' ∈ D := fun c hc => ⟨c, hc, by simp⟩
  refine ev_of_exists (fun r => ?_) fun r u h h' c hc g hg hg' =>
    h' c hc g (h.trans hg) (h.trans hg')
  obtain ⟨r₁, h1, h1'⟩ := ev_sub hD hDi r
  have h2 := h1' r₁ (.refl _)
  by_cases hex : ∃ c₀ ∈ C, c₀ * s ≠ s' ∧ ∃ g, Pre r₁ g ∧ Pre r₁ (s'⁻¹ * c₀ * s * g)
  · obtain ⟨c₀, hc₀, hne, g, hg, hg'⟩ := hex
    set d := s'⁻¹ * c₀ * s with hd
    have hd1 : d ≠ 1 := fun h => hne (by
      have : s' * d = s' := by rw [h, mul_one]
      rw [hd] at this
      rw [← this]; group)
    obtain ⟨x, hx1, hx2, -⟩ := exists_nc g (d * g) default
    obtain ⟨r₂, h3, h4⟩ := ev_off hd1 (g * lt x)
    refine ⟨r₂, h1.trans ((hg.trans (pre_snoc hx1)).trans h3), fun c hc u hu hu' => ?_⟩
    exfalso
    have h5 : Pre r₁ (d * u) :=
      (hg'.trans (pre_snoc hx2)).trans (pre_translate hx1 hx2 (h3.trans hu))
    have h6 : Pre r₁ (s'⁻¹ * c * s * u) := ((hg.trans (pre_snoc hx1)).trans h3).trans hu'
    have h7 : s'⁻¹ * (c * c₀⁻¹) * s' = 1 := by
      by_contra h
      refine h2 _ (hDm _ (mul_mem hc (inv_mem hc₀))) h _ h5 ?_
      convert h6 using 1
      rw [hd]; group
    have h8 : c = c₀ := by
      have : s' * (s'⁻¹ * (c * c₀⁻¹) * s') * s'⁻¹ = 1 := by rw [h7]; group
      rw [← mul_inv_eq_one, ← this]; group
    subst h8
    exact h4 r₂ (.refl _) u hu hu'
  · refine ⟨r₁, h1, fun c hc g hg hg' => ?_⟩
    by_contra h
    exact hex ⟨c, hc, h, g, hg, hg'⟩

/-- Cyclic subgroups of the free group of rank two have infinite index. -/
private lemma not_finiteIndex_zpowers (w : F) : ¬ (Subgroup.zpowers w).FiniteIndex := by
  intro h
  obtain ⟨n, hn, -, i, hi⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero h.index_ne_zero (FreeGroup.of true)
  obtain ⟨m, hm, -, j, hj⟩ :=
    Subgroup.exists_pow_mem_of_index_ne_zero h.index_ne_zero (FreeGroup.of false)
  simp only at hi hj
  have e : FreeGroup.of true ^ ((n : ℤ) * j) = FreeGroup.of false ^ ((m : ℤ) * i) := by
    rw [zpow_mul, zpow_mul, zpow_natCast, zpow_natCast, ← hi, ← hj, ← zpow_mul, ← zpow_mul,
      mul_comm]
  have := eq_of_of_zpow_eq_of_zpow (by decide) e
  have hj0 : j = 0 := by
    rcases mul_eq_zero.mp this.1 with h | h
    · omega
    · exact h
  rw [hj0, zpow_zero] at hj
  exact hm.ne' (by simpa using (congrArg FreeGroup.norm hj).symm)

/-- The operation `θ` keeps the ping-pong property on small cylinders. -/
private def Adm (θ : F → F) : Prop := Ev fun r => ∀ h, PP r h → PP r (θ h)

private lemma adm_twist (y : F) : Adm fun h => h * h * y * h⁻¹ := by
  by_cases hy : y = 1
  · subst hy
    exact fun r => ⟨r, .refl r, fun u _ h hh => by simpa using hh⟩
  refine ((ev_off hy).and (ev_off (inv_ne_one.mpr hy))).mono ?_
  rintro r ⟨h1, h2⟩ h hh
  set t := h * h * y * h⁻¹ with ht
  have p1 : ∀ g, ¬ Pre r g → Pre r (h * g) := by simpa using hh 1 one_ne_zero
  have p2 : ∀ g, ¬ Pre r g → Pre r (h * (h * g)) := by
    simpa [zpow_ofNat, pow_two, mul_assoc] using hh 2 two_ne_zero
  have m1 : ∀ g, ¬ Pre r g → Pre r (h⁻¹ * g) := by simpa using hh (-1) (by decide)
  have m2 : ∀ g, ¬ Pre r g → Pre r (h⁻¹ * (h⁻¹ * g)) := by
    have := hh (-2) (by decide)
    simpa [zpow_neg, zpow_ofNat, pow_two, mul_assoc] using this
  have pos : ∀ n : ℕ, ∀ g, ¬ Pre r g → ∃ g', ¬ Pre r g' ∧ t ^ (n + 1) * g = h * (h * g') := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact ⟨y * (h⁻¹ * g), h1 _ (m1 g hg), by rw [ht]; group⟩
    | succ n ih =>
      intro g hg
      obtain ⟨g', hg', e⟩ := ih g hg
      exact ⟨y * (h * g'), h1 _ (p1 _ hg'), by rw [pow_succ', mul_assoc, e, ht]; group⟩
  have neg : ∀ n : ℕ, ∀ g, ¬ Pre r g → ∃ g', ¬ Pre r g' ∧ t⁻¹ ^ (n + 1) * g = h * g' := by
    intro n
    induction n with
    | zero =>
      intro g hg
      exact ⟨y⁻¹ * (h⁻¹ * (h⁻¹ * g)), h2 _ (m2 g hg), by rw [ht]; group⟩
    | succ n ih =>
      intro g hg
      obtain ⟨g', hg', e⟩ := ih g hg
      exact ⟨y⁻¹ * (h⁻¹ * g'), h2 _ (m1 _ hg'), by rw [pow_succ', mul_assoc, e, ht]; group⟩
  intro n hn g hg
  rcases lt_or_gt_of_ne hn with hn | hn
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = -((m : ℤ) + 1) := ⟨(-n - 1).toNat, by omega⟩
    obtain ⟨g', hg', e⟩ := neg m g hg
    have : t ^ (-((m : ℤ) + 1)) = t⁻¹ ^ (m + 1) := by
      rw [zpow_neg, ← inv_zpow]; norm_cast
    rw [this, e]; exact p1 _ hg'
  · obtain ⟨m, rfl⟩ : ∃ m : ℕ, n = (m : ℤ) + 1 := ⟨(n - 1).toNat, by omega⟩
    obtain ⟨g', hg', e⟩ := pos m g hg
    have : t ^ ((m : ℤ) + 1) = t ^ (m + 1) := by norm_cast
    rw [this, e]; exact p2 _ hg'

private lemma adm_conj {w : F} (hw : w ≠ 1) : Adm fun h => h * w * h⁻¹ := by
  have hfg : (Subgroup.zpowers w).FG := (Subgroup.fg_iff _).mpr
    ⟨{w}, (Subgroup.zpowers_eq_closure w).symm, Set.finite_singleton w⟩
  refine (ev_sub hfg (not_finiteIndex_zpowers w)).mono fun r hr h hh n hn g hg => ?_
  have e : (h * w * h⁻¹) ^ n * g = h ^ (1 : ℤ) * (w ^ n * (h ^ (-1 : ℤ) * g)) := by
    rw [conj_zpow]; group
  rw [e]
  refine hh 1 one_ne_zero _ (hr _ ⟨n, rfl⟩ ?_ _ (hh (-1) (by decide) g hg))
  exact fun h => hn ((IsMulTorsionFree.zpow_eq_one_iff_right hw).mp h)

/-! ### Freely independent families

`Ind C p` says that the family `p` freely generates a free complement of the subgroup `C`. -/

/-- `E` is the graph of a homomorphism from `C` to `K`. -/
private structure Gr {K : Type} [Group K] (C : Subgroup F) (E : Subgroup (F × K)) : Prop where
  dom : ∀ e ∈ E, e.1 ∈ C
  ex : ∀ c ∈ C, ∃ k, (c, k) ∈ E
  fn : ∀ e ∈ E, e.1 = 1 → e.2 = 1

/-- The subgroup generated by the pairs `(p i, k i)`. -/
private def cl {K : Type} [Group K] {I : Type} (p : I → F) (k : I → K) : Subgroup (F × K) :=
  Subgroup.closure (Set.range fun i => (p i, k i))

/-- The family `p` freely generates a free complement of `C`: every homomorphism from `C` to a
group, given by its graph `E`, extends to the subgroup generated by `C` and `p` with arbitrary
values `k i` at `p i`. -/
private def Ind {I : Type} (C : Subgroup F) (p : I → F) : Prop :=
  ∀ (K : Type) [Group K] (E : Subgroup (F × K)), Gr C E → ∀ k : I → K,
    ∀ e ∈ E ⊔ cl p k, e.1 = 1 → e.2 = 1

/-- The subgroup generated by `C` and the family `p`. -/
private def adj {I : Type} (C : Subgroup F) (p : I → F) : Subgroup F :=
  C ⊔ Subgroup.closure (Set.range p)

variable {I J L : Type} {C : Subgroup F} {K : Type} [Group K] {E : Subgroup (F × K)}

private lemma mem_cl (p : I → F) (k : I → K) (i : I) : (p i, k i) ∈ cl p k :=
  Subgroup.subset_closure ⟨i, rfl⟩

private lemma le_adj (C : Subgroup F) (p : I → F) : C ≤ adj C p := le_sup_left

private lemma mem_adj (C : Subgroup F) (p : I → F) (i : I) : p i ∈ adj C p :=
  le_sup_right (a := C) (Subgroup.subset_closure ⟨i, rfl⟩)

private lemma adj_le {D : Subgroup F} {p : I → F} (h : C ≤ D) (hp : ∀ i, p i ∈ D) : adj C p ≤ D :=
  sup_le h ((Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact hp i))

private lemma cl_le {p : I → F} {k : I → K} (h : ∀ i, (p i, k i) ∈ E) : cl p k ≤ E :=
  (Subgroup.closure_le _).mpr (by rintro _ ⟨i, rfl⟩; exact h i)

private lemma Gr.uniq (h : Gr C E) {a b : F × K} (ha : a ∈ E) (hb : b ∈ E) (e : a.1 = b.1) :
    a = b := by
  have := h.fn (a * b⁻¹) (mul_mem ha (inv_mem hb)) (by simp [e])
  exact Prod.ext e (by simpa [mul_inv_eq_one] using this)

/-- The extension of a homomorphism from `C` to the subgroup generated by `C` and a freely
independent family. -/
private lemma Gr.extend (h : Gr C E) {p : I → F} (hp : Ind C p) (k : I → K) :
    Gr (adj C p) (E ⊔ cl p k) := by
  have hm : (E ⊔ cl p k).map (MonoidHom.fst F K) = adj C p := by
    have h1 : E.map (MonoidHom.fst F K) = C := by
      ext c; constructor
      · rintro ⟨e, he, rfl⟩; exact h.dom e he
      · intro hc; obtain ⟨k, hk⟩ := h.ex c hc; exact ⟨_, hk, rfl⟩
    rw [Subgroup.map_sup, h1, adj, cl, MonoidHom.map_closure, ← Set.range_comp]
    rfl
  refine ⟨fun e he => ?_, fun c hc => ?_, hp K E h k⟩
  · rw [← hm]; exact ⟨e, he, rfl⟩
  · rw [← hm] at hc; obtain ⟨e, he, rfl⟩ := hc; exact ⟨e.2, he⟩

/-- The graph of the trivial homomorphism. -/
private lemma Gr.triv (C : Subgroup F) (K : Type) [Group K] : Gr C (C.prod (⊥ : Subgroup K)) where
  dom _ h := h.1
  ex _ hc := ⟨1, hc, rfl⟩
  fn _ h _ := h.2

private lemma cl_sum (p : I → F) (q : J → F) (k : I → K) (l : J → K) :
    cl (Sum.elim p q) (Sum.elim k l) = cl p k ⊔ cl q l := by
  rw [cl, cl, cl, ← Subgroup.closure_union]
  congr 1
  ext x; simp

private lemma adj_sum (C : Subgroup F) (p : I → F) (q : J → F) :
    adj C (Sum.elim p q) = adj (adj C p) q := by
  rw [adj, adj, adj, Set.Sum.elim_range, Subgroup.closure_union, sup_assoc]

/-- Families that are freely independent one after the other are freely independent together. -/
private lemma Ind.trans {p : I → F} {q : J → F} (h : Ind C p) (h' : Ind (adj C p) q) :
    Ind C (Sum.elim p q) := by
  intro K _ E hE k
  obtain ⟨k, l, rfl⟩ : ∃ a b, k = Sum.elim a b := ⟨_, _, (Sum.elim_comp_inl_inr k).symm⟩
  rw [cl_sum, ← sup_assoc]
  exact h' K _ (hE.extend h k) l

private lemma Ind.comp {p : I → F} (h : Ind C p) {f : J → I} (hf : Function.Injective f) :
    Ind C (p ∘ f) := by
  intro K _ E hE k e he
  refine h K E hE (Function.extend f k 1) e (sup_le_sup_left (cl_le fun j => ?_) E he)
  have := mem_cl p (Function.extend f k 1) (f j)
  rwa [hf.extend_apply] at this

/-- The second part of a freely independent family is freely independent of the subgroup generated
by `C` and the first part. -/
private lemma Ind.right {p : I → F} {q : J → F} (h : Ind C (Sum.elim p q)) : Ind (adj C p) q := by
  intro K _ E hE l e he
  have hk : ∀ i, ∃ k, (p i, k) ∈ E := fun i => hE.ex _ (mem_adj C p i)
  choose k hk using hk
  let E₀ : Subgroup (F × K) := E ⊓ C.prod ⊤
  have h0 : Gr C E₀ := by
    refine ⟨fun e he => he.2.1, fun c hc => ?_, fun e he => hE.fn e he.1⟩
    obtain ⟨k, hk⟩ := hE.ex c (le_adj C p hc)
    exact ⟨k, hk, hc, trivial⟩
  have hp : Ind C p := h.comp (f := Sum.inl) Sum.inl_injective
  have h1 := h0.extend hp k
  have h2 : E₀ ⊔ cl p k ≤ E := sup_le inf_le_left (cl_le hk)
  have h3 : E ≤ E₀ ⊔ cl p k := fun e he => by
    obtain ⟨k', hk'⟩ := h1.ex e.1 (hE.dom e he)
    rwa [hE.uniq he (h2 hk') rfl]
  refine h K E₀ h0 (Sum.elim k l) e ?_
  rw [cl_sum, ← sup_assoc]
  exact sup_le_sup_right h3 _ he

private lemma Ind.left {p : I → F} {q : J → F} (h : Ind C (Sum.elim p q)) : Ind C p :=
  h.comp (f := Sum.inl) Sum.inl_injective

/-- Nontrivial powers of a member of a freely independent family lie outside `C`. -/
private lemma Ind.pow_not_mem {p : I → F} (h : Ind C p) (i : I) {n : ℤ} (hn : n ≠ 0) :
    p i ^ n ∉ C := by
  intro hc
  have h1 : (p i, Multiplicative.ofAdd (1 : ℤ)) ∈
      C.prod (⊥ : Subgroup (Multiplicative ℤ)) ⊔ cl p fun _ => Multiplicative.ofAdd (1 : ℤ) :=
    le_sup_right (a := C.prod _) (mem_cl p (fun _ => Multiplicative.ofAdd (1 : ℤ)) i)
  have h2 : (p i ^ n, (1 : Multiplicative ℤ)) ∈
      C.prod (⊥ : Subgroup (Multiplicative ℤ)) ⊔ cl p fun _ => Multiplicative.ofAdd (1 : ℤ) :=
    le_sup_left (b := cl p _) ⟨hc, rfl⟩
  have := h _ _ (Gr.triv C _) _ _ (mul_mem (zpow_mem h1 n) (inv_mem h2)) (by simp)
  exact hn (by simpa [← ofAdd_zsmul] using this)

/-- A subgroup with a nonempty freely independent family has infinite index. -/
private lemma Ind.not_finiteIndex {p : I → F} (h : Ind C p) (i : I) : ¬ C.FiniteIndex := by
  intro hf
  obtain ⟨n, hn, -, hm⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hf.index_ne_zero (p i)
  exact h.pow_not_mem i (n := n) (by omega) (by simpa using hm)

/-- An element that conjugates one member of a freely independent family to another lies outside
`C`. -/
private lemma Ind.conj_not_mem {p : I → F} (h : Ind C p) {i j : I} (hij : i ≠ j) {l : F}
    (hl : p j = l * p i * l⁻¹) : l ∉ C := by
  classical
  intro hc
  let k : I → Multiplicative ℤ := fun a => if a = i then Multiplicative.ofAdd (1 : ℤ) else 1
  have hi := le_sup_right (a := C.prod (⊥ : Subgroup (Multiplicative ℤ))) (mem_cl p k i)
  have hj := le_sup_right (a := C.prod (⊥ : Subgroup (Multiplicative ℤ))) (mem_cl p k j)
  have hl' : (l, (1 : Multiplicative ℤ)) ∈ C.prod (⊥ : Subgroup (Multiplicative ℤ)) ⊔ cl p k :=
    le_sup_left (b := cl p k) ⟨hc, rfl⟩
  have := h _ _ (Gr.triv C _) k _
    (mul_mem (mul_mem (mul_mem hl' hi) (inv_mem hl')) (inv_mem hj)) (by simp [hl])
  simp [k, hij.symm] at this

/-- Multiplying the members of a freely independent family by elements of `C` keeps it freely
independent. -/
private lemma Ind.mul_right {p : I → F} (h : Ind C p) {g : I → F} (hg : ∀ i, g i ∈ C) :
    Ind C fun i => p i * g i := by
  intro K _ E hE k e he
  have hk : ∀ i, ∃ k, (g i, k) ∈ E := fun i => hE.ex _ (hg i)
  choose l hl using hk
  refine h K E hE (fun i => k i * (l i)⁻¹) e (sup_le le_sup_left (cl_le fun i => ?_) he)
  have := mul_mem (le_sup_right (a := E) (mem_cl p (fun i => k i * (l i)⁻¹) i))
    (le_sup_left (b := cl p (fun i => k i * (l i)⁻¹)) (hl i))
  simpa using this

/-- Every group `K` embeds in a group in which a given element of `K` is a cube. -/
private lemma exists_cube_root (K : Type) [Group K] (k : K) :
    ∃ (δ : K →* Equiv.Perm (K × Fin 3)) (t : Equiv.Perm (K × Fin 3)),
      Function.Injective δ ∧ t ^ 3 = δ k := by
  let δ : K →* Equiv.Perm (K × Fin 3) :=
    { toFun := fun a => ⟨fun x => (a * x.1, x.2), fun x => (a⁻¹ * x.1, x.2),
        fun x => by simp, fun x => by simp⟩
      map_one' := by ext x <;> simp
      map_mul' := fun a b => by ext x <;> simp [mul_assoc] }
  let t : Equiv.Perm (K × Fin 3) :=
    { toFun := fun x => match x with
        | (a, 0) => (a, 1)
        | (a, 1) => (a, 2)
        | (a, 2) => (k * a, 0)
      invFun := fun x => match x with
        | (a, 0) => (k⁻¹ * a, 2)
        | (a, 1) => (a, 0)
        | (a, 2) => (a, 1)
      left_inv := by rintro ⟨a, i⟩; fin_cases i <;> simp
      right_inv := by rintro ⟨a, i⟩; fin_cases i <;> simp }
  refine ⟨δ, t, fun a b h => ?_, Equiv.ext ?_⟩
  · simpa [δ] using congrArg (fun e : Equiv.Perm (K × Fin 3) => (e (1, 0)).1) h
  · rintro ⟨a, i⟩
    fin_cases i <;> simp [δ, t, pow_succ, Equiv.Perm.mul_apply]

/-- If `a` is freely independent of `C`, so is its cube, and neither `a` nor its square lies in the
subgroup generated by `C` and the cube. -/
private lemma Ind.cube {a : F} (h : Ind C fun _ : Unit => a) :
    Ind C (fun _ : Unit => a ^ 3) ∧ a ∉ adj C (fun _ : Unit => a ^ 3) ∧
      a ^ 2 ∉ adj C (fun _ : Unit => a ^ 3) := by
  constructor
  · intro K _ E hE k e he h1
    obtain ⟨δ, t, hδ, ht⟩ := exists_cube_root K (k ())
    let D : F × K →* F × Equiv.Perm (K × Fin 3) := (MonoidHom.id F).prodMap δ
    have hE' : Gr C (E.map D) := by
      refine ⟨?_, fun c hc => ?_, ?_⟩
      · rintro _ ⟨e, he, rfl⟩; exact hE.dom e he
      · obtain ⟨k, hk⟩ := hE.ex c hc; exact ⟨δ k, _, hk, rfl⟩
      · rintro _ ⟨e, he, rfl⟩ h
        have := hE.fn e he h
        simp [D, this]
    have h2 : (E ⊔ cl (fun _ : Unit => a ^ 3) k).map D ≤
        E.map D ⊔ cl (fun _ : Unit => a) fun _ => t := by
      rw [Subgroup.map_sup]
      refine sup_le_sup_left (Subgroup.map_le_iff_le_comap.mpr (cl_le fun i => ?_)) _
      have := pow_mem (mem_cl (fun _ : Unit => a) (fun _ => t) i) 3
      have e : D (a ^ 3, k i) = (a, t) ^ 3 := by simp [D, ht]
      rw [Subgroup.mem_comap, e]; exact this
    have := h _ _ hE' (fun _ => t) (D e) (h2 ⟨e, he, rfl⟩) h1
    exact hδ (by simpa [D] using this)
  · let k : Unit → Multiplicative (ZMod 3) := fun _ => Multiplicative.ofAdd 1
    have key : ∀ n : ℕ, a ^ n ∈ adj C (fun _ : Unit => a ^ 3) →
        (Multiplicative.ofAdd (1 : ZMod 3)) ^ n = 1 := by
      intro n hn
      have h1 : ∀ g ∈ adj C (fun _ : Unit => a ^ 3), (g, (1 : Multiplicative (ZMod 3))) ∈
          C.prod (⊥ : Subgroup (Multiplicative (ZMod 3))) ⊔ cl (fun _ : Unit => a) k := by
        have : adj C (fun _ : Unit => a ^ 3) ≤
            (C.prod (⊥ : Subgroup (Multiplicative (ZMod 3))) ⊔ cl (fun _ : Unit => a) k).comap
              (MonoidHom.inl F (Multiplicative (ZMod 3))) := by
          refine adj_le (fun c hc => ?_) fun i => ?_
          · exact le_sup_left (b := cl (fun _ : Unit => a) k)
              (show (c, (1 : Multiplicative (ZMod 3))) ∈ C.prod ⊥ from ⟨hc, rfl⟩)
          · have := pow_mem (le_sup_right (a := C.prod (⊥ : Subgroup (Multiplicative (ZMod 3))))
              (mem_cl (fun _ : Unit => a) k i)) 3
            have e : (a, k i) ^ 3 = (a ^ 3, 1) := Prod.ext rfl
              (show (Multiplicative.ofAdd (1 : ZMod 3)) ^ 3 = 1 by decide)
            rw [e] at this
            exact this
        exact fun g hg => this hg
      have h2 := pow_mem (le_sup_right (a := C.prod (⊥ : Subgroup (Multiplicative (ZMod 3))))
        (mem_cl (fun _ : Unit => a) k ())) n
      have := h _ _ (Gr.triv C _) k _ (mul_mem h2 (inv_mem (h1 _ hn))) (by simp)
      simpa [k] using this
    exact ⟨fun hn => absurd (key 1 (by simpa using hn)) (by decide),
      fun hn => absurd (key 2 hn) (by decide)⟩

/-! ### The ping-pong lemma -/

/-- The ping-pong lemma for a subgroup `C` and a family `p`. -/
private lemma ind_of_pp [Nonempty J] (C : Subgroup F) (p : J → F) (Y : J → Set F)
    (hY : ∀ j, (Y j).Nonempty) (z : F) (hz : ∀ j, z ∉ Y j)
    (hC : ∀ c ∈ C, ∀ j k, ∀ g ∈ Y j, c * g ∈ Y k → c = 1 ∧ j = k)
    (hp : ∀ j, ∀ n : ℤ, n ≠ 0 → ∀ g, g ∉ Y j → p j ^ n * g ∈ Y j) : Ind C p := by
  intro K _ E hE k e he
  let H : Option J → Subgroup (F × K) := fun o => o.elim E fun j => Subgroup.zpowers (p j, k j)
  let f : ∀ o, H o →* F := fun o => (MonoidHom.fst F K).comp (H o).subtype
  let X : Option J → Set F := fun o => o.elim {g | ∀ j, g ∉ Y j} Y
  have hdisj : ∀ {j k g}, g ∈ Y j → g ∈ Y k → j = k := fun {j k g} h1 h2 =>
    (hC 1 (one_mem C) j k g h1 (by simpa using h2)).2
  have ppow : ∀ j, ∀ n : ℤ, p j ^ n = 1 → n = 0 := by
    intro j n hn
    by_contra h0
    have := hp j n h0 z (hz j)
    rw [hn, one_mul] at this
    exact hz j this
  have inj : Function.Injective (Monoid.CoprodI.lift f) := by
    refine Monoid.CoprodI.lift_injective_of_ping_pong f (.inr ?_) X ?_ ?_ ?_
    · obtain ⟨j⟩ := ‹Nonempty J›
      refine ⟨some j, ?_⟩
      have : Infinite (H (some j)) := by
        refine Infinite.of_injective
          (fun n : ℤ => (⟨(p j, k j) ^ n, n, rfl⟩ : H (some j))) fun m n h => ?_
        have h1 : p j ^ m = p j ^ n := congrArg (fun x => x.1.1) h
        have := ppow j (m - n) (by rw [zpow_sub, h1, mul_inv_cancel])
        omega
      exact Cardinal.ofNat_le_aleph0.trans (Cardinal.aleph0_le_mk _)
    · rintro (_ | j)
      · exact ⟨z, hz⟩
      · exact hY j
    · rintro (_ | j) (_ | j') h
      · exact (h rfl).elim
      · exact Set.disjoint_left.mpr fun g h1 h2 => h1 j' h2
      · exact Set.disjoint_left.mpr fun g h1 h2 => h2 j h1
      · exact Set.disjoint_left.mpr fun g h1 h2 => h (congrArg some (hdisj h1 h2))
    · rintro (_ | j) (_ | j') h ⟨x, hx⟩ hx1 _ ⟨g, hg, rfl⟩
      · exact (h rfl).elim
      · intro l hl
        have h1 := (hC x.1 (hE.dom x hx) j' l g hg hl).1
        exact hx1 (Subtype.ext (Prod.ext h1 (hE.fn x hx h1)))
      all_goals
        obtain ⟨n, rfl⟩ := hx
        have hn : n ≠ 0 := by rintro rfl; exact hx1 (Subtype.ext (zpow_zero _))
      · exact hp j n hn g (hg j)
      · exact hp j n hn g fun h' => h (congrArg some (hdisj h' hg))
  let Φ : Monoid.CoprodI (fun o => H o) →* F × K := Monoid.CoprodI.lift fun o => (H o).subtype
  have hΦ : (MonoidHom.fst F K).comp Φ = Monoid.CoprodI.lift f := by
    ext o x; simp [Φ, f]
  have hr : E ⊔ cl p k ≤ Φ.range := by
    refine sup_le (fun e he => ⟨Monoid.CoprodI.of (i := none) ⟨e, he⟩, by simp [Φ]⟩)
      (cl_le fun j => ⟨Monoid.CoprodI.of (i := some j) ⟨_, Subgroup.mem_zpowers _⟩, by simp [Φ]⟩)
  obtain ⟨x, rfl⟩ := hr he
  intro h1
  have : x = 1 := inj (by
    rw [_root_.map_one, ← hΦ]; exact h1)
  rw [this, _root_.map_one]; rfl

/-! ### Freely independent families in small cylinders -/

/-- Every cylinder contains countably many pairwise disjoint cylinders. -/
private lemma exists_disjoint (I : Type) [Countable I] (r : F) : ∃ ρ : I → F, (∀ i, Pre r (ρ i)) ∧
    ∀ i j g, Pre (ρ i) g → Pre (ρ j) g → i = j := by
  suffices ∃ ρ : ℕ → F, (∀ i, Pre r (ρ i)) ∧ ∀ i j g, i < j → Pre (ρ i) g → ¬ Pre (ρ j) g by
    obtain ⟨ρ, h1, h2⟩ := this
    obtain ⟨f, hf⟩ := exists_injective_nat I
    refine ⟨ρ ∘ f, fun i => h1 _, fun i j g hi hj => hf ?_⟩
    rcases lt_trichotomy (f i) (f j) with h | h | h
    · exact (h2 _ _ g h hi hj).elim
    · exact h
    · exact (h2 _ _ g h hj hi).elim
  have hx : ∀ g : F, ∃ x y, NC g x ∧ NC g y ∧ x ≠ y := fun g => by
    obtain ⟨x, h1, -, -⟩ := exists_nc g g default
    obtain ⟨y, h2, -, h3⟩ := exists_nc g g x
    exact ⟨x, y, h1, h2, h3.symm⟩
  choose x y h1 h2 h3 using hx
  let R : ℕ → F := fun n => Nat.rec r (fun _ g => g * lt (y g)) n
  have hR : ∀ n, R (n + 1) = R n * lt (y (R n)) := fun _ => rfl
  have mono : ∀ m n, m ≤ n → Pre (R m) (R n) := by
    intro m n h
    induction n, h using Nat.le_induction with
    | base => exact .refl _
    | succ n _ ih => exact ih.trans (by rw [hR]; exact pre_snoc (h2 _))
  refine ⟨fun n => R n * lt (x (R n)), fun n => (mono 0 n n.zero_le).trans (pre_snoc (h1 _)),
    fun m n g h ha hb => ?_⟩
  have h4 : Pre (R m * lt (y (R m))) g := by
    rw [← hR]; exact ((mono _ _ h).trans (pre_snoc (h1 _))).trans hb
  have h5 := List.prefix_of_prefix_length_le ha h4 (by
    rw [word_snoc (h1 _), word_snoc (h2 _)]; simp)
  rw [word_snoc (h1 _), word_snoc (h2 _)] at h5
  have h6 := h5.eq_of_length (by simp)
  exact h3 (R m) (by simpa using h6)

/-- Freely independent families inside small cylinders, translated by the elements `s j`. -/
private lemma exists_family₀ [Finite J] [Nonempty J] [Countable I] (hC : C.FG)
    (hi : ¬ C.FiniteIndex) (ι : J → I)
    (s : J → F) (θ : J → F → F) (hθ : ∀ j, Adm (θ j))
    (hs : ∀ j k, ι j = ι k → s k * (s j)⁻¹ ∈ C → j = k) :
    ∃ h : I → F, Ind C fun j => s j * θ j (h (ι j)) * (s j)⁻¹ := by
  let S : Option J → F := fun o => o.elim 1 s
  have ev : Ev fun r => (∀ x : Option J × Option J, ∀ c ∈ C, ∀ g, Pre r g →
      Pre r ((S x.2)⁻¹ * c * S x.1 * g) → c * S x.1 = S x.2) ∧
      ∀ j, ∀ h, PP r h → PP r (θ j h) :=
    (Ev.all fun x : Option J × Option J => ev_pair hC hi (S x.1) (S x.2)).and (Ev.all hθ)
  obtain ⟨r, -, hr⟩ := ev 1
  obtain ⟨ρ, hρ, hρ'⟩ := exists_disjoint (Option I) r
  choose h hh using fun i => exists_pp (ρ (some i))
  have hS := (hr r (.refl r)).1
  refine ⟨h, ind_of_pp C _ (fun j => {g | Pre (ρ (some (ι j))) ((s j)⁻¹ * g)})
    (fun j => ⟨s j * ρ (some (ι j)), ?_⟩) (ρ none) (fun j hj => ?_) ?_ ?_⟩
  · simpa using Pre.refl _
  · have h1 := hS (none, some j) 1 (one_mem C) (ρ none) (hρ none)
      (by simpa [S] using (hρ _).trans hj)
    have h2 : s j = 1 := by simpa [S] using h1.symm
    have h3 : Pre (ρ (some (ι j))) (ρ none) := by simpa [h2] using hj
    exact Option.some_ne_none _ (hρ' _ _ _ h3 (.refl _))
  · intro c hc j k g hg hg'
    have h1 := hS (some j, some k) c hc ((s j)⁻¹ * g) ((hρ _).trans hg)
      (by simpa [S, mul_assoc] using (hρ _).trans hg')
    have h1 : c * s j = s k := h1
    have h2 : (s k)⁻¹ * (c * g) = (s j)⁻¹ * g := by rw [← h1]; group
    have h3 := hρ' _ _ _ hg (by rw [← h2]; exact hg')
    have h4 : j = k := hs j k (Option.some_injective _ h3) (by rw [← h1]; simpa using hc)
    subst h4
    exact ⟨by simpa using h1, rfl⟩
  · intro j n hn g hg
    have := (hr (ρ (some (ι j))) (hρ _)).2 j _ (hh (ι j)) n hn ((s j)⁻¹ * g) hg
    change Pre _ _
    rw [conj_zpow]
    convert this using 1
    group

/-- Freely independent families as in `exists_family₀` that also avoid finitely many given elements
and keep the index infinite. -/
private lemma exists_family [Finite J] [Countable I] [Finite L] (hC : C.FG) (hi : ¬ C.FiniteIndex)
    (ι : J → I)
    (s : J → F) (θ : J → F → F) (hθ : ∀ j, Adm (θ j))
    (hs : ∀ j k, ι j = ι k → s k * (s j)⁻¹ ∈ C → j = k) (l : L → F) (hl : ∀ a, l a ∉ C) :
    ∃ h : I → F, Ind C (fun j => s j * θ j (h (ι j)) * (s j)⁻¹) ∧
      ¬ (adj C fun j => s j * θ j (h (ι j)) * (s j)⁻¹).FiniteIndex ∧
      ∀ a, l a ∉ adj C fun j => s j * θ j (h (ι j)) * (s j)⁻¹ := by
  have : Countable L := Finite.to_countable
  let ι' : J ⊕ ((L × Bool) ⊕ Unit) → I ⊕ (L ⊕ Unit) :=
    Sum.map ι (Sum.map Prod.fst id)
  let s' : J ⊕ ((L × Bool) ⊕ Unit) → F :=
    Sum.elim s (Sum.elim (fun x => if x.2 then l x.1 else 1) 1)
  let θ' : J ⊕ ((L × Bool) ⊕ Unit) → F → F := Sum.elim θ fun _ => id
  obtain ⟨h, hh⟩ := exists_family₀ (J := J ⊕ ((L × Bool) ⊕ Unit)) hC hi ι' s' θ' (by
      rintro (j | j)
      · exact hθ j
      · exact fun r => ⟨r, .refl r, fun _ _ _ h => h⟩) (by
      rintro (j | ⟨a, x⟩ | j) (k | ⟨b, y⟩ | k) h1 h2 <;> simp only [ι', Sum.map_inl, Sum.map_inr,
        Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h1
      · exact congrArg _ (hs j k h1 h2)
      · obtain rfl : a = b := h1
        have h3 := hl a
        have h4 : (l a)⁻¹ ∉ C := fun h => h3 (by simpa using h)
        cases x <;> cases y <;> simp_all [s']
      · rfl)
  have e : (fun j => s' j * θ' j (h (ι' j)) * (s' j)⁻¹) =
      Sum.elim (fun j => s j * θ j (h (Sum.inl (ι j))) * (s j)⁻¹)
        fun x => s' (.inr x) * h (ι' (.inr x)) * (s' (.inr x))⁻¹ := by
    ext (j | j) <;> rfl
  rw [e] at hh
  have hr := hh.right
  refine ⟨fun i => h (.inl i), hh.left, hr.not_finiteIndex (.inr ()), fun a => ?_⟩
  refine hr.conj_not_mem (i := .inl (a, false)) (j := .inl (a, true)) (by simp) ?_
  simp [s', ι']

/-- A freely independent family together with its conjugate by an element `a` outside `C`. -/
private lemma exists_pair_family (I : Type) [Finite I] [Finite L] (hC : C.FG) (hi : ¬ C.FiniteIndex)
    {a : F}
    (ha : a ∉ C) (l : L → F) (hl : ∀ a, l a ∉ C) :
    ∃ π : I → F, Ind C (Sum.elim π fun i => a * π i * a⁻¹) ∧
      ¬ (adj C (Sum.elim π fun i => a * π i * a⁻¹)).FiniteIndex ∧
      ∀ x, l x ∉ adj C (Sum.elim π fun i => a * π i * a⁻¹) := by
  have : Countable I := Finite.to_countable
  obtain ⟨π, hπ⟩ := exists_family hC hi (J := I ⊕ I) (I := I) (Sum.elim id id)
    (Sum.elim (fun _ => 1) fun _ => a) (fun _ => id) (fun _ r => ⟨r, .refl r, fun _ _ _ h => h⟩) (by
      have h4 : a⁻¹ ∉ C := fun h => ha (by simpa using h)
      rintro (j | j) (k | k) h1 h2 <;> simp_all) l hl
  have e : (Sum.elim π fun i => a * π i * a⁻¹) = fun j : I ⊕ I =>
      (Sum.elim (fun _ => 1) fun _ => a : I ⊕ I → F) j * id (π (Sum.elim id id j)) *
        ((Sum.elim (fun _ => 1) fun _ => a : I ⊕ I → F) j)⁻¹ := by
    ext (j | j) <;> simp
  exact ⟨π, by rwa [e]⟩

/-! ### Amalgamation data

A subgroup `D` of the product of two copies of the free group whose two projections are injective
is the graph of an isomorphism between the subgroups `CA D` and `CB D`; it gives an amalgamated
product. Enlarging `D` means passing to a quotient. -/

/-- Subgroups of the product of two copies of the free group. -/
private abbrev R := Subgroup (F × F)

/-- The first projection of `D`. -/
private def CA (D : R) : Subgroup F := D.map (MonoidHom.fst F F)

/-- The second projection of `D`. -/
private def CB (D : R) : Subgroup F := D.map (MonoidHom.snd F F)

/-- Finitely generated graphs of isomorphisms between subgroups of infinite index. -/
private structure Good (D : R) : Prop where
  fg : D.FG
  l : ∀ e ∈ D, e.1 = 1 → e.2 = 1
  r : ∀ e ∈ D, e.2 = 1 → e.1 = 1
  il : ¬ (CA D).FiniteIndex
  ir : ¬ (CB D).FiniteIndex

/-- The subgroup `D` with the two factors exchanged. -/
private def sw (D : R) : R := D.map (MulEquiv.prodComm : F × F ≃* F × F).toMonoidHom

private lemma mem_sw {D : R} {e : F × F} : e ∈ sw D ↔ e.swap ∈ D := by
  constructor
  · rintro ⟨x, hx, rfl⟩; simpa using hx
  · intro h; exact ⟨_, h, by simp⟩

private lemma sw_sw (D : R) : sw (sw D) = D := by ext e; simp [mem_sw]

private lemma sw_mono {D D' : R} (h : D ≤ D') : sw D ≤ sw D' := Subgroup.map_mono h

private lemma mem_CA {D : R} {a : F} : a ∈ CA D ↔ ∃ b, (a, b) ∈ D := by simp [CA]

private lemma mem_CB {D : R} {b : F} : b ∈ CB D ↔ ∃ a, (a, b) ∈ D := by simp [CB]

private lemma CA_sw (D : R) : CA (sw D) = CB D := by ext a; simp [mem_CA, mem_CB, mem_sw]

private lemma CB_sw (D : R) : CB (sw D) = CA D := by ext a; simp [mem_CA, mem_CB, mem_sw]

private lemma fg_map {G H : Type} [Group G] [Group H] {C : Subgroup G} (h : C.FG) (f : G →* H) :
    (C.map f).FG := haveI : IsMulFG C := h; inferInstanceAs (IsMulFG (C.map f))

private lemma Good.symm {D : R} (h : Good D) : Good (sw D) where
  fg := fg_map h.fg _
  l e he := h.r _ (mem_sw.mp he)
  r e he := h.l _ (mem_sw.mp he)
  il := by rw [CA_sw]; exact h.ir
  ir := by rw [CB_sw]; exact h.il

private lemma Good.fgA {D : R} (h : Good D) : (CA D).FG := fg_map h.fg _

private lemma Good.fgB {D : R} (h : Good D) : (CB D).FG := fg_map h.fg _

private lemma Good.gr {D : R} (h : Good D) : Gr (CA D) D where
  dom e he := ⟨e, he, rfl⟩
  ex _ hc := mem_CA.mp hc
  fn := h.l

variable {I J L : Type}

private lemma fg_adj [Finite I] {C : Subgroup F} (h : C.FG) (p : I → F) : (adj C p).FG :=
  h.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_range p⟩)

private lemma CA_sup (D : R) (p q : I → F) : CA (D ⊔ cl p q) = adj (CA D) p := by
  rw [CA, Subgroup.map_sup, cl, MonoidHom.map_closure, ← Set.range_comp]; rfl

private lemma CB_sup (D : R) (p q : I → F) : CB (D ⊔ cl p q) = adj (CB D) q := by
  rw [CB, Subgroup.map_sup, cl, MonoidHom.map_closure, ← Set.range_comp]; rfl

private lemma sw_sup (D : R) (p q : I → F) : sw (D ⊔ cl p q) = sw D ⊔ cl q p := by
  rw [sw, Subgroup.map_sup, cl, MonoidHom.map_closure, ← Set.range_comp]; rfl

/-- Adding pairs whose components are freely independent of the two projections. -/
private lemma Good.ext [Finite I] {D : R} (h : Good D) {p q : I → F} (hp : Ind (CA D) p)
    (hq : Ind (CB D) q) (ip : ¬ (adj (CA D) p).FiniteIndex)
    (iq : ¬ (adj (CB D) q).FiniteIndex) : Good (D ⊔ cl p q) where
  fg := h.fg.sup ((Subgroup.fg_iff _).mpr ⟨_, rfl, Set.finite_range _⟩)
  l := hp F D h.gr q
  r e he h1 := by
    have h2 := h.symm.gr
    rw [CA_sw] at h2
    refine hq F (sw D) h2 p e.swap ?_ h1
    rw [← sw_sup, mem_sw]; simpa using he
  il := by rwa [CA_sup]
  ir := by rwa [CB_sup]

private lemma not_fi_of_le {C D : Subgroup F} (h : C ≤ D) (hD : ¬ D.FiniteIndex) :
    ¬ C.FiniteIndex :=
  fun _ => hD (Subgroup.finiteIndex_of_le h)

/-- Splitting a freely independent family `P` into two parts. -/
private lemma Ind.sub {X X₁ X₂ : Type} {C : Subgroup F} {P : X → F} (h : Ind C P) (f₁ : X₁ → X)
    (f₂ : X₂ → X) (hf : Function.Injective (Sum.elim f₁ f₂)) {p₁ : X₁ → F} {p₂ : X₂ → F}
    (e₁ : ∀ x, p₁ x = P (f₁ x)) (e₂ : ∀ x, p₂ x = P (f₂ x)) : Ind (adj C p₁) p₂ := by
  obtain rfl : p₁ = P ∘ f₁ := funext e₁
  obtain rfl : p₂ = P ∘ f₂ := funext e₂
  refine Ind.right (p := P ∘ f₁) ?_
  have := h.comp hf
  rwa [Sum.comp_elim] at this

/-- The homomorphisms `f` and `g` of the two copies agree on the pairs of `D`. -/
private def Sat {K : Type} [Group K] (f g : F →* K) (D : R) : Prop := ∀ e ∈ D, f e.1 = g e.2

private lemma Sat.mono {K : Type} [Group K] {f g : F →* K} {D D' : R} (h : Sat f g D')
    (hD : D ≤ D') :
    Sat f g D := fun e he => h e (hD he)

private lemma Sat.pair {K : Type} [Group K] {f g : F →* K} {D : R} {p q : I → F}
    (h : Sat f g (D ⊔ cl p q)) (i : I) : f (p i) = g (q i) :=
  h _ (le_sup_right (a := D) (mem_cl p q i))

private lemma Sat.symm {K : Type} [Group K] {f g : F →* K} {D : R} (h : Sat f g (sw D)) :
    Sat g f D :=
  fun e he => (h e.swap (mem_sw.mpr (by simpa using he))).symm

/-- The product of the elements `g x.1 * f x.2` over the pairs `x` of a list. -/
private def val {K : Type} [Group K] (f g : F →* K) (m : List (F × F)) : K :=
  (m.map fun x => g x.1 * f x.2).prod

/-! ### Carrying free elements along an alternating word -/

private lemma inj_four {I S : Type} : Function.Injective
    (Sum.elim (Sum.elim (fun i : I => (.inr (.inr i) : (I ⊕ S) ⊕ (I ⊕ I))) fun i => .inl (.inl i))
      (Sum.elim (fun i => .inr (.inl i)) fun i => .inl (.inr i))) := by
  rintro ((x | x) | (x | x)) ((y | y) | (y | y)) e <;> cases e <;> rfl

private lemma inj_four' {I S : Type} : Function.Injective
    (Sum.elim (Sum.elim (fun i : I => (.inr (.inl i) : (I ⊕ S) ⊕ (I ⊕ I))) fun i => .inr (.inr i))
      (Sum.elim (fun i => .inl (.inl i)) fun i => .inl (.inr i))) := by
  rintro ((x | x) | (x | x)) ((y | y) | (y | y)) e <;> cases e <;> rfl

/-- Pairs can be added so that conjugation by the alternating word `m` carries the family `β` of the
second copy to the family `h` of the first copy, while the families `σ` and `τ` stay freely
independent. -/
private lemma connect {I S T : Type} [Finite I] [Finite S] [Finite T] (m : List (F × F)) :
    ∀ (D : R) (_ : Good D) (h β : I → F) (σ : S → F) (τ : T → F)
    (_ : Ind (CA D) (Sum.elim h σ)) (_ : Ind (CB D) (Sum.elim β τ))
    (_ : ¬ (adj (CA D) (Sum.elim h σ)).FiniteIndex)
    (_ : ¬ (adj (CB D) (Sum.elim β τ)).FiniteIndex)
    (_ : ∀ x ∈ m, x.2 ∉ adj (CA D) (Sum.elim h σ))
    (_ : ∀ x ∈ m, x.1 ∉ adj (CB D) (Sum.elim β τ)),
    ∃ D', D ≤ D' ∧ Good D' ∧ Ind (CA D') σ ∧ Ind (CB D') τ ∧
      ¬ (adj (CA D') σ).FiniteIndex ∧ ¬ (adj (CB D') τ).FiniteIndex ∧
      ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D' →
        ∀ i, val f g m * g (β i) * (val f g m)⁻¹ = f (h i) := by
  induction m with
  | nil =>
    intro D hD h β σ τ h1 h2 i1 i2 _ _
    refine ⟨D ⊔ cl h β, le_sup_left, hD.ext h1.left h2.left ?_ ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact not_fi_of_le (by rw [adj_sum]; exact le_adj _ _) i1
    · exact not_fi_of_le (by rw [adj_sum]; exact le_adj _ _) i2
    · rw [CA_sup]; exact h1.right
    · rw [CB_sup]; exact h2.right
    · rwa [CA_sup, ← adj_sum]
    · rwa [CB_sup, ← adj_sum]
    · intro K _ f g hs i
      simpa [val] using (hs.pair i).symm
  | cons x m ih =>
    obtain ⟨b, a⟩ := x
    intro D hD h β σ τ h1 h2 i1 i2 m1 m2
    obtain ⟨π, hπ, iπ, lπ⟩ := exists_pair_family (L := Fin m.length) I
      (fg_adj hD.fgA (Sum.elim h σ)) i1
      (m1 (b, a) (by simp)) (fun i => (m.get i).2) fun i => m1 _ (by simp)
    obtain ⟨κ, hκ, iκ, lκ⟩ := exists_pair_family (L := Fin m.length) I
      (fg_adj hD.fgB (Sum.elim β τ)) i2
      (m2 (b, a) (by simp)) (fun i => (m.get i).1) fun i => m2 _ (by simp)
    have tA := h1.trans hπ
    have tB := h2.trans hκ
    rw [← adj_sum] at iπ iκ lπ lκ
    let p : I ⊕ I → F := Sum.elim (fun i => a * π i * a⁻¹) h
    let q : I ⊕ I → F := Sum.elim κ fun i => b * κ i * b⁻¹
    have a1 : Ind (adj (CA D) p) (Sum.elim π σ) := by
      refine tA.sub (Sum.elim (fun i => .inr (.inr i)) fun i => .inl (.inl i))
        (Sum.elim (fun i => .inr (.inl i)) fun i => .inl (.inr i)) inj_four ?_ ?_
      · rintro (x | x) <;> rfl
      · rintro (x | x) <;> rfl
    have a2 : Ind (adj (CB D) q) (Sum.elim β τ) := by
      refine tB.sub (Sum.elim (fun i => .inr (.inl i)) fun i => .inr (.inr i))
        (Sum.elim (fun i => .inl (.inl i)) fun i => .inl (.inr i)) inj_four' ?_ ?_
      · rintro (x | x) <;> rfl
      · rintro (x | x) <;> rfl
    have a3 : Ind (CA D) p := by
      have := (tA.comp inj_four).comp (f := Sum.inl) Sum.inl_injective
      convert this using 1
      ext (x | x) <;> rfl
    have a4 : Ind (CB D) q := by
      have := (tB.comp inj_four').comp (f := Sum.inl) Sum.inl_injective
      convert this using 1
      ext (x | x) <;> rfl
    let PA := Sum.elim (Sum.elim h σ) (Sum.elim π fun i => a * π i * a⁻¹)
    let PB := Sum.elim (Sum.elim β τ) (Sum.elim κ fun i => b * κ i * b⁻¹)
    have l1 : adj (adj (CA D) p) (Sum.elim π σ) ≤
        adj (CA D) (Sum.elim (Sum.elim h σ) (Sum.elim π fun i => a * π i * a⁻¹)) := by
      refine adj_le (adj_le (le_adj _ _) ?_) ?_
      · rintro (i | i)
        · exact mem_adj (CA D) PA (.inr (.inr i))
        · exact mem_adj (CA D) PA (.inl (.inl i))
      · rintro (i | i)
        · exact mem_adj (CA D) PA (.inr (.inl i))
        · exact mem_adj (CA D) PA (.inl (.inr i))
    have l2 : adj (adj (CB D) q) (Sum.elim β τ) ≤
        adj (CB D) (Sum.elim (Sum.elim β τ) (Sum.elim κ fun i => b * κ i * b⁻¹)) := by
      refine adj_le (adj_le (le_adj _ _) ?_) ?_
      · rintro (i | i)
        · exact mem_adj (CB D) PB (.inr (.inl i))
        · exact mem_adj (CB D) PB (.inr (.inr i))
      · rintro (i | i)
        · exact mem_adj (CB D) PB (.inl (.inl i))
        · exact mem_adj (CB D) PB (.inl (.inr i))
    have hD1 : Good (D ⊔ cl p q) := hD.ext a3 a4
      (not_fi_of_le ((le_adj _ _).trans l1) iπ) (not_fi_of_le ((le_adj _ _).trans l2) iκ)
    obtain ⟨D', h3, h4, h5, h6, h7, h8, h9⟩ := ih (D ⊔ cl p q) hD1 π β σ τ
      (by rwa [CA_sup]) (by rwa [CB_sup])
      (by rw [CA_sup]; exact not_fi_of_le l1 iπ) (by rw [CB_sup]; exact not_fi_of_le l2 iκ)
      (fun x hx hc => by
        rw [CA_sup] at hc
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        exact lπ i (l1 hc))
      (fun x hx hc => by
        rw [CB_sup] at hc
        obtain ⟨i, rfl⟩ := List.get_of_mem hx
        exact lκ i (l2 hc))
    refine ⟨D', le_sup_left.trans h3, h4, h5, h6, h7, h8, fun K _ f g hs i => ?_⟩
    have e1 : f (a * π i * a⁻¹) = g (κ i) := (hs.mono h3).pair (p := p) (q := q) (.inl i)
    have e2 : f (h i) = g (b * κ i * b⁻¹) := (hs.mono h3).pair (p := p) (q := q) (.inr i)
    have e3 := h9 K f g hs i
    have e4 : val f g ((b, a) :: m) = g b * f a * val f g m := by simp [val]
    calc _ = g b * (f a * (val f g m * g (β i) * (val f g m)⁻¹) * (f a)⁻¹) * (g b)⁻¹ := by
            rw [e4]; group
      _ = g b * f (a * π i * a⁻¹) * (g b)⁻¹ := by rw [e3]; simp
      _ = f (h i) := by rw [e1, e2]; simp

/-! ### Two elements that generate given elements -/

/-- Given `a` and `b` freely independent of `CA D` and `CB D` such that adjoining `a` to `CA D`
leaves infinite index, pairs can be added so that `⟨f a, g b⟩` contains prescribed `f x` and
`g y`, one from each factor. -/
private lemma absorb {D : R} (hD : Good D) {a b : F} (ha : Ind (CA D) fun _ : Unit => a)
    (hb : Ind (CB D) fun _ : Unit => b) (ia : ¬ (adj (CA D) fun _ : Unit => a).FiniteIndex)
    (x y : F) : ∃ D', D ≤ D' ∧ Good D' ∧ ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D' →
      f x ∈ Subgroup.closure {f a, g b} ∧ g y ∈ Subgroup.closure {f a, g b} := by
  obtain ⟨c1, c2, c3⟩ := ha.cube
  have ic : ¬ (adj (CA D) fun _ : Unit => a ^ 3).FiniteIndex :=
    not_fi_of_le (adj_le (le_adj _ _) fun i => pow_mem (mem_adj (CA D) (fun _ => a) i) 3) ia
  obtain ⟨h, h1, h2, -⟩ := exists_family (J := Fin 3) (I := Unit) (L := Empty) (fg_adj hD.fgA _) ic
    (fun _ => ()) (fun j => a ^ (j : ℕ))
    (fun j => if j = 1 then fun h => h * h * (a⁻¹ * x * a) * h⁻¹ else id) (by
      intro j; split
      · exact adm_twist _
      · exact fun r => ⟨r, .refl r, fun _ _ _ h => h⟩) (by
      have c2' : a⁻¹ ∉ adj (CA D) fun _ : Unit => a ^ 3 := fun h => c2 (by simpa using h)
      have c3' : (a ^ 2)⁻¹ ∉ adj (CA D) fun _ : Unit => a ^ 3 := fun h => c3 (by simpa using h)
      have e : a * (a ^ 2)⁻¹ = a⁻¹ := by group
      have e' : a ^ 2 * a⁻¹ = a := by group
      intro j k _ h
      fin_cases j <;> fin_cases k <;> simp_all) (fun x => x.elim) fun x => x.elim
  obtain ⟨k, k1, k2, -⟩ := exists_family (J := Fin 4) (I := Unit) (L := Empty) hD.fgB hD.ir
    (fun _ => ()) (fun j => b ^ (j : ℕ))
    (fun j => if j = 3 then fun h => h * h * ((b ^ 3)⁻¹ * y * b ^ 3) * h⁻¹ else id) (by
      intro j; split
      · exact adm_twist _
      · exact fun r => ⟨r, .refl r, fun _ _ _ h => h⟩) (by
      intro j k _ h
      by_contra hjk
      refine hb.pow_not_mem () (n := (k : ℤ) - j) (by
        intro h0; exact hjk (Fin.ext (by omega))) ?_
      rwa [zpow_sub, zpow_natCast, zpow_natCast]) (fun x => x.elim) fun x => x.elim
  set p := fun j : Fin 3 => a ^ (j : ℕ) * (if j = 1 then fun h => h * h * (a⁻¹ * x * a) * h⁻¹
    else id) (h ()) * (a ^ (j : ℕ))⁻¹ with hp
  set q := fun j : Fin 4 => b ^ (j : ℕ) * (if j = 3 then fun h => h * h * ((b ^ 3)⁻¹ * y * b ^ 3) *
    h⁻¹ else id) (k ()) * (b ^ (j : ℕ))⁻¹ with hq
  let P : Unit ⊕ Fin 3 → F := Sum.elim (fun _ => a ^ 3) p
  let u : Unit ⊕ Fin 3 → Fin 4 := Sum.elim (fun _ => 0) Fin.succ
  have hu : Function.Injective u := by
    rintro (i | i) (j | j) e
    · rfl
    · exact (Fin.succ_ne_zero j e.symm).elim
    · exact (Fin.succ_ne_zero i e).elim
    · exact congrArg _ (Fin.succ_injective _ e)
  refine ⟨D ⊔ cl P (q ∘ u), le_sup_left, hD.ext (c1.trans h1) (k1.comp hu) ?_ ?_, ?_⟩
  · rwa [adj_sum]
  · exact not_fi_of_le (adj_le (le_adj _ _) fun i => mem_adj (CB D) q (u i)) k2
  intro K _ f g hs
  have r0 : f (a ^ 3) = g (q 0) := hs.pair (p := P) (q := q ∘ u) (.inl ())
  have r1 : f (p 0) = g (q 1) := hs.pair (p := P) (q := q ∘ u) (.inr 0)
  have r2 : f (p 1) = g (q 2) := hs.pair (p := P) (q := q ∘ u) (.inr 1)
  have r3 : f (p 2) = g (q 3) := hs.pair (p := P) (q := q ∘ u) (.inr 2)
  have p0 : p 0 = h () := by simp [hp]
  have p1 : p 1 = a * (h () * h () * (a⁻¹ * x * a) * (h ())⁻¹) * a⁻¹ := by simp [hp]
  have p2 : p 2 = a ^ 2 * h () * (a ^ 2)⁻¹ := by simp [hp]
  have q0 : q 0 = k () := by simp [hq]
  have q1 : q 1 = b * k () * b⁻¹ := by simp [hq]
  have q2 : q 2 = b ^ 2 * k () * (b ^ 2)⁻¹ := by
    have : (2 : Fin 4) ≠ 3 := by decide
    simp [hq, this]
  have q3 : q 3 = b ^ 3 * (k () * k () * ((b ^ 3)⁻¹ * y * b ^ 3) * (k ())⁻¹) * (b ^ 3)⁻¹ := by
    simp [hq]
  set W := Subgroup.closure {f a, g b} with hW
  have wa : f a ∈ W := Subgroup.subset_closure (by simp)
  have wb : g b ∈ W := Subgroup.subset_closure (by simp)
  have wk : g (k ()) ∈ W := by rw [← q0, ← r0, map_pow]; exact pow_mem wa 3
  have wh : f (h ()) ∈ W := by
    rw [← p0, r1, q1, _root_.map_mul, _root_.map_mul, _root_.map_inv]
    exact mul_mem (mul_mem wb wk) (inv_mem wb)
  constructor
  · have w1 : f (p 1) ∈ W := by
      rw [r2, q2]; simp only [_root_.map_mul, _root_.map_inv, map_pow]
      exact mul_mem (mul_mem (pow_mem wb 2) wk) (inv_mem (pow_mem wb 2))
    have e : x = a * ((h ())⁻¹ * (h ())⁻¹ * (a⁻¹ * p 1 * a) * h ()) * a⁻¹ := by rw [p1]; group
    rw [e]; simp only [_root_.map_mul, _root_.map_inv]
    exact mul_mem (mul_mem wa (mul_mem (mul_mem (mul_mem (inv_mem wh) (inv_mem wh))
      (mul_mem (mul_mem (inv_mem wa) w1) wa)) wh)) (inv_mem wa)
  · have w1 : g (q 3) ∈ W := by
      rw [← r3, p2]; simp only [_root_.map_mul, _root_.map_inv, map_pow]
      exact mul_mem (mul_mem (pow_mem wa 2) wh) (inv_mem (pow_mem wa 2))
    have e : y = b ^ 3 * ((k ())⁻¹ * (k ())⁻¹ * ((b ^ 3)⁻¹ * q 3 * b ^ 3) * k ()) * (b ^ 3)⁻¹ := by
      rw [q3]; group
    have wb3 := pow_mem wb 3
    rw [e]; simp only [_root_.map_mul, _root_.map_inv, map_pow]
    exact mul_mem (mul_mem wb3 (mul_mem (mul_mem (mul_mem (inv_mem wk) (inv_mem wk))
      (mul_mem (mul_mem (inv_mem wb3) w1) wb3)) wk)) (inv_mem wb3)

/-! ### Two conjugates that give free elements of both factors -/

/-- Pairs can be added so that some two conjugates of the element `w` generate a subgroup that
contains an element of each copy freely independent of the amalgamated subgroup. -/
private def Start (D : R) (w : ∀ (K : Type) [Group K], (F →* K) → (F →* K) → K) : Prop :=
  ∃ D', D ≤ D' ∧ Good D' ∧ ∃ a b, Ind (CA D') (fun _ : Unit => a) ∧
    Ind (CB D') (fun _ : Unit => b) ∧ ¬ (adj (CA D') fun _ : Unit => a).FiniteIndex ∧
    ¬ (adj (CB D') fun _ : Unit => b).FiniteIndex ∧
    ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D' → ∃ y z : K,
      f a ∈ Subgroup.closure {y * w K f g * y⁻¹, z * w K f g * z⁻¹} ∧
      g b ∈ Subgroup.closure {y * w K f g * y⁻¹, z * w K f g * z⁻¹}

/-- The property `Start` for a nontrivial element of the first copy. -/
private lemma start_left {D : R} (hD : Good D) {w : F} (hw : w ≠ 1) : Start D fun _ _ f _ => f w :=
    by
  obtain ⟨h, h1, h2, -⟩ := exists_family (J := Unit ⊕ Unit) (I := Unit ⊕ Unit)
    (L := Empty) hD.fgA hD.il
    id (fun _ => 1) (fun _ h => h * w * h⁻¹) (fun _ => adm_conj hw) (fun j k h _ => h)
    (fun x => x.elim) fun x => x.elim
  obtain ⟨t, ht⟩ : ∃ t, t ∉ CB D := by
    by_contra! hc
    refine hD.ir ?_
    rw [(Subgroup.eq_top_iff' _).mpr hc]; infer_instance
  obtain ⟨v, v1, v2, -⟩ := exists_pair_family (L := Empty) Unit hD.fgB hD.ir ht (fun x => x.elim)
    fun x => x.elim
  set p := fun j : Unit ⊕ Unit => 1 * (h (id j) * w * (h (id j))⁻¹) * (1 : F)⁻¹ with hp
  have hp' : p = Sum.elim (fun _ => p (.inl ())) fun _ => p (.inr ()) := by
    ext (j | j) <;> rfl
  have hv : v = fun _ => v () := rfl
  rw [hp'] at h1 h2
  rw [adj_sum] at h2 v2
  refine ⟨D ⊔ cl (fun _ => p (.inl ())) v, le_sup_left, hD.ext h1.left v1.left
    (not_fi_of_le (le_adj _ _) h2) (not_fi_of_le (le_adj _ _) v2),
    p (.inr ()), t * v () * t⁻¹, ?_, ?_, ?_, ?_, ?_⟩
  · rw [CA_sup]; exact h1.right
  · rw [CB_sup]; exact v1.right
  · rwa [CA_sup]
  · rwa [CB_sup]
  · intro K _ f g hs
    have e := hs.pair ()
    refine ⟨f (h (.inr ())), g t * f (h (.inl ())), ?_, ?_⟩
    · refine Subgroup.subset_closure (.inl ?_)
      simp [hp]
    · refine Subgroup.subset_closure (.inr ?_)
      rw [_root_.map_mul, _root_.map_mul, ← e]
      simp [hp, mul_assoc]

/-- The property `Start` for a nontrivial element of the second copy. -/
private lemma start_right {D : R} (hD : Good D) {w : F} (hw : w ≠ 1) : Start D fun _ _ _ g => g w :=
    by
  obtain ⟨D', h1, h2, a, b, h3, h4, h5, h6, h7⟩ := start_left hD.symm hw
  refine ⟨sw D', by rw [← sw_sw D]; exact sw_mono h1, h2.symm, b, a, ?_, ?_, ?_, ?_, ?_⟩
  · rwa [CA_sw]
  · rwa [CB_sw]
  · rwa [CA_sw]
  · rwa [CB_sw]
  · intro K _ f g hs
    obtain ⟨y, z, h8, h9⟩ := h7 K g f hs.symm
    exact ⟨y, z, h9, h8⟩

/-- The property `Start` for a word without letters in the amalgamated subgroups. -/
private lemma start_mixed {D : R} (hD : Good D) {a b : F} {m : List (F × F)} (ha : a ∉ CA D)
    (hb : b ∉ CB D) (hm : ∀ x ∈ m, x.1 ∉ CB D ∧ x.2 ∉ CA D) :
    Start D fun _ _ f g => f a * val f g m * g b := by
  obtain ⟨π, p1, p2, p3⟩ := exists_pair_family (L := Fin m.length) (Unit ⊕ Unit) hD.fgA hD.il ha
    (fun i => (m.get i).2) fun i => (hm _ (by simp)).2
  obtain ⟨κ, k1, k2, k3⟩ := exists_pair_family (L := Fin m.length) (Unit ⊕ Unit) hD.fgB hD.ir hb
    (fun i => (m.get i).1) fun i => (hm _ (by simp)).1
  -- the names of the free elements
  let x₀ := π (.inl ())
  let x₁ := π (.inr ())
  let y₀ := κ (.inl ())
  let y₁ := κ (.inr ())
  let u : Unit → F := fun _ => a * x₁ * a⁻¹
  let v : Unit → F := fun _ => y₀
  let σ : Unit → F := fun _ => a * x₀ * a⁻¹
  let τ : Unit → F := fun _ => y₁
  let h : Unit ⊕ Unit → F := π
  let β : Unit ⊕ Unit → F := fun i => b * κ i * b⁻¹
  have q1 : Ind (adj (CA D) u) (Sum.elim h σ) := by
    refine p1.sub (fun _ => .inr (.inr ()))
      (Sum.elim (fun i => .inl i) fun _ => .inr (.inl ())) ?_ (fun _ => rfl) ?_
    · rintro (x | (x | x) | x) (y | (y | y) | y) e <;> cases e <;> rfl
    · rintro (x | x) <;> rfl
  have q2 : Ind (adj (CB D) v) (Sum.elim β τ) := by
    refine k1.sub (fun _ => .inl (.inl ()))
      (Sum.elim (fun i => .inr i) fun _ => .inl (.inr ())) ?_ (fun _ => rfl) ?_
    · rintro (x | (x | x) | x) (y | (y | y) | y) e <;> cases e <;> rfl
    · rintro (x | x) <;> rfl
  have l1 : adj (adj (CA D) u) (Sum.elim h σ) ≤
      adj (CA D) (Sum.elim π fun i => a * π i * a⁻¹) := by
    refine adj_le (adj_le (le_adj _ _) fun _ => ?_) ?_
    · exact mem_adj (CA D) (Sum.elim π fun i => a * π i * a⁻¹) (.inr (.inr ()))
    · rintro (i | i)
      · exact mem_adj (CA D) (Sum.elim π fun i => a * π i * a⁻¹) (.inl i)
      · exact mem_adj (CA D) (Sum.elim π fun i => a * π i * a⁻¹) (.inr (.inl ()))
  have l2 : adj (adj (CB D) v) (Sum.elim β τ) ≤
      adj (CB D) (Sum.elim κ fun i => b * κ i * b⁻¹) := by
    refine adj_le (adj_le (le_adj _ _) fun _ => ?_) ?_
    · exact mem_adj (CB D) (Sum.elim κ fun i => b * κ i * b⁻¹) (.inl (.inl ()))
    · rintro (i | i)
      · exact mem_adj (CB D) (Sum.elim κ fun i => b * κ i * b⁻¹) (.inr i)
      · exact mem_adj (CB D) (Sum.elim κ fun i => b * κ i * b⁻¹) (.inl (.inr ()))
  have a1 : Ind (CA D) u := p1.comp (f := fun _ : Unit => .inr (.inr ())) fun _ _ _ => rfl
  have a2 : Ind (CB D) v := k1.comp (f := fun _ : Unit => .inl (.inl ())) fun _ _ _ => rfl
  have hD1 : Good (D ⊔ cl u v) := hD.ext a1 a2
    (not_fi_of_le ((le_adj _ _).trans l1) p2) (not_fi_of_le ((le_adj _ _).trans l2) k2)
  obtain ⟨D', h3, h4, h5, h6, h7, h8, h9⟩ := connect m (D ⊔ cl u v) hD1 h β σ τ
    (by rwa [CA_sup]) (by rwa [CB_sup])
    (by rw [CA_sup]; exact not_fi_of_le l1 p2) (by rw [CB_sup]; exact not_fi_of_le l2 k2)
    (fun x hx hc => by
      rw [CA_sup] at hc
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact p3 i (l1 hc))
    (fun x hx hc => by
      rw [CB_sup] at hc
      obtain ⟨i, rfl⟩ := List.get_of_mem hx
      exact k3 i (l2 hc))
  have huv : (u (), v ()) ∈ D' := h3 (le_sup_right (a := D) (mem_cl u v ()))
  have hu : (u ())⁻¹ ∈ CA D' := inv_mem (mem_CA.mpr ⟨_, huv⟩)
  have hv : (v ())⁻¹ ∈ CB D' := inv_mem (mem_CB.mpr ⟨_, huv⟩)
  refine ⟨D', le_sup_left.trans h3, h4, σ () * (u ())⁻¹, τ () * (v ())⁻¹,
    h5.mul_right fun _ => hu, h6.mul_right fun _ => hv, ?_, ?_, ?_⟩
  · exact not_fi_of_le (adj_le (le_adj _ _) fun i =>
      mul_mem (mem_adj (CA D') σ i) (le_adj _ _ hu)) h7
  · exact not_fi_of_le (adj_le (le_adj _ _) fun i =>
      mul_mem (mem_adj (CB D') τ i) (le_adj _ _ hv)) h8
  intro K _ f g hs
  have e0 : f (u ()) = g (v ()) := hs _ huv
  have e1 : val f g m * g (b * y₀ * b⁻¹) * (val f g m)⁻¹ = f x₀ := h9 K f g hs (.inl ())
  have e2 : val f g m * g (b * y₁ * b⁻¹) * (val f g m)⁻¹ = f x₁ := h9 K f g hs (.inr ())
  set M := val f g m
  set w := f a * M * g b with hw
  have e3 : w * f (u ()) * w⁻¹ = f (σ ()) := by
    calc _ = f a * (M * g (b * y₀ * b⁻¹) * M⁻¹) * (f a)⁻¹ := by
            rw [e0, hw]; simp only [_root_.map_mul, _root_.map_inv, v]; group
      _ = _ := by rw [e1]; simp [σ]
  have e4 : w * g (τ ()) * w⁻¹ = f (u ()) := by
    calc _ = f a * (M * g (b * y₁ * b⁻¹) * M⁻¹) * (f a)⁻¹ := by
            rw [hw]; simp only [_root_.map_mul, _root_.map_inv, τ]; group
      _ = _ := by rw [e2]; simp [u]
  refine ⟨1, f (u ()), ?_, ?_⟩
  · have e5 : f (σ () * (u ())⁻¹) = 1 * w * 1⁻¹ * (f (u ()) * w * (f (u ()))⁻¹)⁻¹ := by
      rw [_root_.map_mul, _root_.map_inv, ← e3]; group
    rw [e5]
    exact mul_mem (Subgroup.subset_closure (.inl rfl))
      (inv_mem (Subgroup.subset_closure (.inr rfl)))
  · have e6 : g (τ ()) = w⁻¹ * f (u ()) * w := by rw [← e4]; group
    have e5 : g (τ () * (v ())⁻¹) = (1 * w * 1⁻¹)⁻¹ * (f (u ()) * w * (f (u ()))⁻¹) := by
      rw [_root_.map_mul, _root_.map_inv, ← e0, e6]; group
    rw [e5]
    exact mul_mem (inv_mem (Subgroup.subset_closure (.inl rfl)))
      (Subgroup.subset_closure (.inr rfl))

/-! ### Alternating words -/

/-- The product of the elements `f x.1 * g x.2` over the pairs `x` of a list. -/
private def word {K : Type} [Group K] (f g : F →* K) (l : List (F × F)) : K :=
  (l.map fun x => f x.1 * g x.2).prod

/-- The elements `w` and `w'` are conjugate wherever the pairs of `D` hold. -/
private def Cj (D : R) (w w' : ∀ (K : Type) [Group K], (F →* K) → (F →* K) → K) : Prop :=
  ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D → ∃ k : K, w K f g = k * w' K f g * k⁻¹

private lemma Cj.trans {D : R} {w w' w'' : ∀ (K : Type) [Group K], (F →* K) → (F →* K) → K}
    (h : Cj D w w') (h' : Cj D w' w'') : Cj D w w'' := by
  intro K _ f g hs
  obtain ⟨k, hk⟩ := h K f g hs
  obtain ⟨l, hl⟩ := h' K f g hs
  exact ⟨k * l, by rw [hk, hl]; group⟩

private lemma word_append {K : Type} [Group K] (f g : F →* K) (l l' : List (F × F)) :
    word f g (l ++ l') = word f g l * word f g l' := by simp [word]

private lemma word_cons {K : Type} [Group K] (f g : F →* K) (x : F × F) (l : List (F × F)) :
    word f g (x :: l) = f x.1 * g x.2 * word f g l := by simp [word]

/-- A nonempty word without letters in the amalgamated subgroups, written with `val`. -/
private lemma word_val (D : R) (l : List (F × F)) : ∀ a b : F, a ∉ CA D → b ∉ CB D →
    (∀ x ∈ l, x.1 ∉ CA D ∧ x.2 ∉ CB D) →
    ∃ m b', b' ∉ CB D ∧ (∀ x ∈ m, x.1 ∉ CB D ∧ x.2 ∉ CA D) ∧
      ∀ (K : Type) [Group K] (f g : F →* K),
        word f g ((a, b) :: l) = f a * val f g m * g b' := by
  induction l with
  | nil =>
    intro a b _ hb _
    exact ⟨[], b, hb, by simp, fun K _ f g => by simp [word, val]⟩
  | cons x l ih =>
    intro a b _ hb hl
    obtain ⟨m, b', h1, h2, h3⟩ := ih x.1 x.2 (hl x (by simp)).1 (hl x (by simp)).2
      fun y hy => hl y (by simp [hy])
    refine ⟨(b, x.1) :: m, b', h1, ?_, fun K _ f g => ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact ⟨hb, (hl x (by simp)).1⟩
      · exact h2 y hy
    · rw [word_cons, h3]; simp [val, mul_assoc]

/-- The word `l` is conjugate to an element of one copy or to a nonempty word without letters in the
amalgamated subgroups. -/
private def NormalForm (D : R) (l : List (F × F)) : Prop :=
    (∃ a, Cj D (fun _ _ f g => word f g l) fun _ _ f _ => f a) ∨
    (∃ b, Cj D (fun _ _ f g => word f g l) fun _ _ _ g => g b) ∨
    ∃ l', l' ≠ [] ∧ (∀ x ∈ l', x.1 ∉ CA D ∧ x.2 ∉ CB D) ∧
      Cj D (fun _ _ f g => word f g l) fun _ _ f g => word f g l'

/-- Every word has a normal form. -/
private lemma exists_normalForm (D : R) (l : List (F × F)) : NormalForm D l := by
  induction hn : l.length generalizing l with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp hn
    exact .inl ⟨1, fun K _ f g _ => ⟨1, by simp [word]⟩⟩
  | succ n ih =>
    have next : ∀ l' : List (F × F), l'.length = n →
        Cj D (fun _ _ f g => word f g l) (fun _ _ f g => word f g l') → NormalForm D l :=
          fun l' h1 h2 => by
      rcases ih l' h1 with ⟨a, h⟩ | ⟨b, h⟩ | ⟨m, h3, h4, h⟩
      · exact .inl ⟨a, h2.trans h⟩
      · exact .inr (.inl ⟨b, h2.trans h⟩)
      · exact .inr (.inr ⟨m, h3, h4, h2.trans h⟩)
    by_cases hA : ∃ x ∈ l, x.1 ∈ CA D
    · obtain ⟨x, hx, hxA⟩ := hA
      obtain ⟨c, hc⟩ := mem_CA.mp hxA
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      rcases List.eq_nil_or_concat (t ++ s) with h | ⟨u, y, h⟩
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
        refine .inr (.inl ⟨c * x.2, fun K _ f g hs => ⟨1, ?_⟩⟩)
        simp [word, show f x.1 = g c from hs _ hc]
      · rw [List.concat_eq_append] at h
        refine next (u ++ [(y.1, y.2 * (c * x.2))]) ?_ fun K _ f g hs =>
          ⟨word f g s * g (c * x.2), ?_⟩
        · have := congrArg List.length h
          simp at this hn ⊢; omega
        · have e := congrArg (word f g) h
          rw [word_append, word_append] at e
          have e1 : f x.1 = g c := hs _ hc
          have e2 : word f g [y] = f y.1 * g y.2 := by simp [word]
          have e3 : word f g [(y.1, y.2 * (c * x.2))] = f y.1 * g y.2 * g (c * x.2) := by
            simp [word, mul_assoc]
          simp only [word_append, word_cons f g x]
          rw [e3, ← mul_assoc (word f g u), ← e2, ← e, e1, _root_.map_mul]
          group
    by_cases hB : ∃ x ∈ l, x.2 ∈ CB D
    · obtain ⟨x, hx, hxB⟩ := hB
      obtain ⟨c, hc⟩ := mem_CB.mp hxB
      obtain ⟨s, t, rfl⟩ := List.append_of_mem hx
      rcases h : t ++ s with _ | ⟨y, u⟩
      · obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h
        refine .inl ⟨x.1 * c, fun K _ f g hs => ⟨1, ?_⟩⟩
        simp [word, show f c = g x.2 from hs _ hc]
      · refine next ((x.1 * c * y.1, y.2) :: u) ?_ fun K _ f g hs => ⟨word f g s, ?_⟩
        · have := congrArg List.length h
          simp at this hn ⊢; omega
        · have e := congrArg (word f g) h
          rw [word_append, word_cons] at e
          have e1 : f c = g x.2 := hs _ hc
          simp only [word_append, word_cons, _root_.map_mul]
          have e2 : f x.1 * f c * f y.1 * g y.2 * word f g u =
              f x.1 * f c * (f y.1 * g y.2 * word f g u) := by group
          rw [e2, ← e, e1]
          group
    push Not at hA hB
    exact .inr (.inr ⟨l, by rintro rfl; simp at hn, fun y hy => ⟨hA y hy, hB y hy⟩,
      fun K _ f g _ => ⟨1, by group⟩⟩)

/-! ### The sequence of amalgamation data -/

/-- The first generator; its two copies generate the final group. -/
private def d₁ : F := FreeGroup.of true

/-- The second generator. -/
private def d₂ : F := FreeGroup.of false

/-- The step of the construction, from the property `Start` and `absorb`. -/
private lemma step_of_start {D : R} {l : List (F × F)}
    {w : ∀ (K : Type) [Group K], (F →* K) → (F →* K) → K}
    (h : Start D w) (hc : Cj D (fun _ _ f g => word f g l) w) :
    ∃ D', D ≤ D' ∧ Good D' ∧ ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D' →
      word f g l = 1 ∨ ∃ y z : K,
        f d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} ∧
        g d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} := by
  obtain ⟨D₁, h1, h2, a, b, h3, h4, h5, -, h6⟩ := h
  obtain ⟨D₂, h7, h8, h9⟩ := absorb h2 h3 h4 h5 d₁ d₁
  refine ⟨D₂, h1.trans h7, h8, fun K _ f g hs => .inr ?_⟩
  obtain ⟨y, z, h10, h11⟩ := h6 K f g (hs.mono h7)
  obtain ⟨k, hk⟩ := hc K f g (hs.mono (h1.trans h7))
  have hk : word f g l = k * w K f g * k⁻¹ := hk
  obtain ⟨h12, h13⟩ := h9 K f g hs
  have e : ∀ y : K, y * k⁻¹ * word f g l * (y * k⁻¹)⁻¹ = y * w K f g * y⁻¹ := fun y => by
    rw [hk]; group
  refine ⟨y * k⁻¹, z * k⁻¹, ?_⟩
  rw [e, e]
  have : Subgroup.closure {f a, g b} ≤
      Subgroup.closure {y * w K f g * y⁻¹, z * w K f g * z⁻¹} := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact h10
    · exact h11
  exact ⟨this h12, this h13⟩

/-- Pairs can be added so that the word `l` becomes trivial or two of its conjugates generate a
subgroup that contains both copies of `d₁`. -/
private lemma step {D : R} (hD : Good D) (l : List (F × F)) :
    ∃ D', D ≤ D' ∧ Good D' ∧ ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D' →
      word f g l = 1 ∨ ∃ y z : K,
        f d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} ∧
        g d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} := by
  rcases exists_normalForm D l with ⟨a, h⟩ | ⟨b, h⟩ | ⟨l', h1, h2, h⟩
  · by_cases ha : a = 1
    · refine ⟨D, le_rfl, hD, fun K _ f g hs => .inl ?_⟩
      obtain ⟨k, hk⟩ := h K f g hs
      simpa [ha] using hk
    · exact step_of_start (start_left hD ha) h
  · by_cases hb : b = 1
    · refine ⟨D, le_rfl, hD, fun K _ f g hs => .inl ?_⟩
      obtain ⟨k, hk⟩ := h K f g hs
      simpa [hb] using hk
    · exact step_of_start (start_right hD hb) h
  · obtain _ | ⟨x, l'⟩ := l'
    · exact (h1 rfl).elim
    obtain ⟨m, b, h3, h4, h5⟩ := word_val D l' x.1 x.2 (h2 x (by simp)).1 (h2 x (by simp)).2
      fun y hy => h2 y (by simp [hy])
    refine step_of_start (start_mixed hD (h2 x (by simp)).1 h3 h4)
      (h.trans fun K _ f g _ => ⟨1, ?_⟩)
    change word f g ((x.1, x.2) :: l') = 1 * (f x.1 * val f g m * g b) * 1⁻¹
    rw [h5]; group

/-- The trivial subgroup, which gives the free product of the two copies. -/
private lemma good_bot : Good (⊥ : R) where
  fg := Subgroup.FG.bot
  l e he _ := by rw [Subgroup.mem_bot.mp he]; rfl
  r e he _ := by rw [Subgroup.mem_bot.mp he]; rfl
  il := by
    rw [CA, Subgroup.map_bot]; exact not_fi_of_le bot_le (not_finiteIndex_zpowers d₁)
  ir := by
    rw [CB, Subgroup.map_bot]; exact not_fi_of_le bot_le (not_finiteIndex_zpowers d₁)

/-- A nontrivial element is freely independent of the trivial subgroup. -/
private lemma ind_bot {a : F} (ha : a ≠ 1) : Ind ⊥ fun _ : Unit => a := by
  intro K _ E hE k e he h1
  have hb : E ≤ ⊥ := fun x hx => by
    have h2 := Subgroup.mem_bot.mp (hE.dom x hx)
    exact Subgroup.mem_bot.mpr (Prod.ext h2 (hE.fn x hx h2))
  have hk : (Set.range fun i : Unit => (a, k i)) = {(a, k ())} := Set.range_unique
  rw [le_bot_iff.mp hb, bot_sup_eq, cl, hk, ← Subgroup.zpowers_eq_closure] at he
  obtain ⟨n, rfl⟩ := he
  have h2 : a ^ n = 1 := h1
  rw [IsMulTorsionFree.zpow_eq_one_iff_right ha] at h2
  subst h2
  exact congrArg Prod.snd (zpow_zero (a, k ()))

/-- First term of the sequence: both copies of `d₂` lie in the subgroup generated by the two copies
of `d₁`. -/
private lemma exists_base : ∃ D : R, Good D ∧ ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D →
    f d₂ ∈ Subgroup.closure {f d₁, g d₁} ∧ g d₂ ∈ Subgroup.closure {f d₁, g d₁} := by
  have hA : CA ⊥ = ⊥ := by rw [CA, Subgroup.map_bot]
  have hB : CB ⊥ = ⊥ := by rw [CB, Subgroup.map_bot]
  have h1 : d₁ ≠ 1 := of_ne_one true
  obtain ⟨D, -, h2, h3⟩ := absorb good_bot (a := d₁) (b := d₁) (by rw [hA]; exact ind_bot h1)
    (by rw [hB]; exact ind_bot h1) (by
      rw [hA]
      exact not_fi_of_le (adj_le bot_le fun _ => Subgroup.mem_zpowers d₁)
        (not_finiteIndex_zpowers d₁)) d₂ d₂
  exact ⟨D, h2, h3⟩

/-- The union of the sequence: every word is trivial or has two conjugates that generate a subgroup
containing both copies of `d₁`. -/
private lemma exists_limit : ∃ D : R, (∀ e ∈ D, e.1 = 1 → e.2 = 1) ∧ (∀ e ∈ D, e.2 = 1 → e.1 = 1) ∧
    ∀ (K : Type) [Group K] (f g : F →* K), Sat f g D →
      (f d₂ ∈ Subgroup.closure {f d₁, g d₁} ∧ g d₂ ∈ Subgroup.closure {f d₁, g d₁}) ∧
      ∀ l, word f g l = 1 ∨ ∃ y z : K,
        f d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} ∧
        g d₁ ∈ Subgroup.closure {y * word f g l * y⁻¹, z * word f g l * z⁻¹} := by
  have : Countable F := inferInstanceAs (Countable (Quot _))
  obtain ⟨en, hen⟩ := exists_surjective_nat (List (F × F))
  obtain ⟨D₀, h0, h0'⟩ := exists_base
  choose! nx n1 n2 n3 using fun (D : R) (l : List (F × F)) (hD : Good D) => step hD l
  let S : ℕ → R := fun n => Nat.rec D₀ (fun n D => nx D (en n)) n
  have hS : ∀ n, S (n + 1) = nx (S n) (en n) := fun _ => rfl
  have good : ∀ n, Good (S n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => rw [hS]; exact n2 _ _ ih
  have mono : Monotone S := monotone_nat_of_le_succ fun n => by rw [hS]; exact n1 _ _ (good n)
  have mem : ∀ {e}, e ∈ ⨆ n, S n ↔ ∃ n, e ∈ S n := fun {e} =>
    Subgroup.mem_iSup_of_directed mono.directed_le
  refine ⟨⨆ n, S n, fun e he => ?_, fun e he => ?_, fun K _ f g hs => ⟨?_, fun l => ?_⟩⟩
  · obtain ⟨n, hn⟩ := mem.mp he; exact (good n).l e hn
  · obtain ⟨n, hn⟩ := mem.mp he; exact (good n).r e hn
  · exact h0' K f g (hs.mono (le_iSup S 0))
  · obtain ⟨n, rfl⟩ := hen l
    exact n3 (S n) (en n) (good n) K f g (by rw [← hS]; exact hs.mono (le_iSup S (n + 1)))

/-! ### The amalgamated product -/

/-- The two projections of `D`. -/
private def pr (D : R) (i : Bool) : D →* F :=
  (if i then MonoidHom.fst F F else MonoidHom.snd F F).comp D.subtype

/-- The amalgamated product given by `D`. -/
private abbrev Am (D : R) : Type := Monoid.PushoutI (pr D)

/-- Canonical homomorphism from the first copy of `F` into `Am D` (injective under the projection
hypotheses of `iA_injective`). -/
private def iA (D : R) : F →* Am D := Monoid.PushoutI.of (φ := pr D) true

/-- Canonical homomorphism from the second copy of `F` into `Am D` (injective under the projection
hypotheses of `iB_injective`). -/
private def iB (D : R) : F →* Am D := Monoid.PushoutI.of (φ := pr D) false

private lemma sat_am (D : R) : Sat (iA D) (iB D) D := fun e he =>
  (Monoid.PushoutI.of_apply_eq_base (pr D) true ⟨e, he⟩).trans
    (Monoid.PushoutI.of_apply_eq_base (pr D) false ⟨e, he⟩).symm

/-- Every element of the amalgamated product is the value of a word. -/
private lemma exists_word (D : R) (x : Am D) : ∃ l, x = word (iA D) (iB D) l := by
  induction x using Monoid.PushoutI.induction_on with
  | of i g =>
    cases i
    · exact ⟨[(1, g)], by simp [word, iB]⟩
    · exact ⟨[(g, 1)], by simp [word, iA]⟩
  | base h =>
    refine ⟨[(h.1.1, 1)], ?_⟩
    rw [← Monoid.PushoutI.of_apply_eq_base (pr D) true h]
    simp [word, iA, pr]
  | mul x y hx hy =>
    obtain ⟨l, rfl⟩ := hx
    obtain ⟨l', rfl⟩ := hy
    exact ⟨l ++ l', (word_append _ _ _ _).symm⟩

private lemma pr_injective {D : R} (h1 : ∀ e ∈ D, e.1 = 1 → e.2 = 1)
    (h2 : ∀ e ∈ D, e.2 = 1 → e.1 = 1)
    (i : Bool) : Function.Injective (pr D i) := by
  rw [injective_iff_map_eq_one]
  rintro ⟨e, he⟩ h
  cases i
  · have h : e.2 = 1 := h
    exact Subtype.ext (Prod.ext (h2 e he h) h)
  · have h : e.1 = 1 := h
    exact Subtype.ext (Prod.ext h (h1 e he h))

/-- The alternating list of letters of a list of pairs. -/
private def letters (l : List (F × F)) : List (Σ _ : Bool, F) :=
  l.flatMap fun x => [⟨true, x.1⟩, ⟨false, x.2⟩]

/-- By the normal form theorem, a nonempty word without letters in the amalgamated subgroups is
nontrivial. -/
private lemma word_ne_one {D : R} (h1 : ∀ e ∈ D, e.1 = 1 → e.2 = 1)
    (h2 : ∀ e ∈ D, e.2 = 1 → e.1 = 1)
    {l : List (F × F)} (hl : l ≠ []) (h : ∀ x ∈ l, x.1 ∉ CA D ∧ x.2 ∉ CB D) :
    word (iA D) (iB D) l ≠ 1 := by
  intro hw
  have hr : ∀ y ∈ letters l, y.2 ∉ (pr D y.1).range := by
    intro y hy
    simp only [letters, List.mem_flatMap] at hy
    obtain ⟨x, hx, hy⟩ := hy
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hy
    rcases hy with rfl | rfl
    · rintro ⟨e, he⟩; exact (h x hx).1 ⟨e.1, e.2, he⟩
    · rintro ⟨e, he⟩; exact (h x hx).2 ⟨e.1, e.2, he⟩
  let w : Monoid.CoprodI.Word fun _ : Bool => F :=
    { toList := letters l
      ne_one := fun y hy h => hr y hy (by rw [h]; exact one_mem _)
      chain_ne := by
        clear hw hr hl h
        induction l with
        | nil => simp [letters]
        | cons x l ih =>
          have e : letters (x :: l) = ⟨true, x.1⟩ :: ⟨false, x.2⟩ :: letters l := rfl
          rw [e, List.isChain_cons_cons]
          refine ⟨by simp, ?_⟩
          cases l with
          | nil => simp [letters]
          | cons y l =>
            have e : letters (y :: l) = ⟨true, y.1⟩ :: ⟨false, y.2⟩ :: letters l := rfl
            rw [e] at ih ⊢
            rw [List.isChain_cons_cons]
            exact ⟨by simp, ih⟩ }
  have hp : Monoid.PushoutI.ofCoprodI (φ := pr D) w.prod = word (iA D) (iB D) l := by
    change Monoid.PushoutI.ofCoprodI (φ := pr D)
      ((letters l).map fun y => Monoid.CoprodI.of y.2).prod = _
    clear hw hr hl h w
    induction l with
    | nil => simp [letters, word]
    | cons x l ih =>
      have e : letters (x :: l) = ⟨true, x.1⟩ :: ⟨false, x.2⟩ :: letters l := rfl
      rw [e, word_cons, ← ih]
      simp [iA, iB, mul_assoc]
  have := Monoid.PushoutI.Reduced.eq_empty_of_mem_range (φ := pr D) (pr_injective h1 h2) (w := w)
    hr (by rw [hp, hw]; exact one_mem _)
  have h3 : letters l = [] := congrArg Monoid.CoprodI.Word.toList this
  cases l with
  | nil => exact hl rfl
  | cons x l => simp [letters] at h3

private lemma iA_injective {D : R} (h1 : ∀ e ∈ D, e.1 = 1 → e.2 = 1)
    (h2 : ∀ e ∈ D, e.2 = 1 → e.1 = 1) :
    Function.Injective (iA D) := Monoid.PushoutI.of_injective (pr_injective h1 h2) true

private lemma iB_injective {D : R} (h1 : ∀ e ∈ D, e.1 = 1 → e.2 = 1)
    (h2 : ∀ e ∈ D, e.2 = 1 → e.1 = 1) :
    Function.Injective (iB D) := Monoid.PushoutI.of_injective (pr_injective h1 h2) false

/-- Under the two projection-kernel hypotheses on `D`, `Am D` (pushout of two copies of the
rank-two free group `F` over `D`) has no nontrivial element of finite order. -/
private lemma am_torsionFree {D : R} (h1 : ∀ e ∈ D, e.1 = 1 → e.2 = 1)
    (h2 : ∀ e ∈ D, e.2 = 1 → e.1 = 1)
    (x : Am D) (hx : x ≠ 1) : ¬ IsOfFinOrder x := by
  intro hf
  obtain ⟨n, hn, hxn⟩ := isOfFinOrder_iff_pow_eq_one.mp hf
  obtain ⟨l, rfl⟩ := exists_word D x
  have inj : ∀ (i : F →* Am D), Function.Injective i → ∀ a k,
      word (iA D) (iB D) l = k * i a * k⁻¹ → False := by
    intro i hi a k hk
    apply hx
    rw [hk, conj_pow] at hxn
    have h3 : i (a ^ n) = 1 := by
      rw [map_pow]
      simpa [mul_inv_eq_one] using hxn
    have h4 : a = 1 := by
      have := hi (h3.trans (_root_.map_one i).symm)
      simpa [hn.ne'] using this
    rw [hk, h4]; simp
  rcases exists_normalForm D l with ⟨a, h⟩ | ⟨b, h⟩ | ⟨l', h3, h4, h⟩
  · obtain ⟨k, hk⟩ := h _ _ _ (sat_am D)
    exact inj _ (iA_injective h1 h2) a k hk
  · obtain ⟨k, hk⟩ := h _ _ _ (sat_am D)
    exact inj _ (iB_injective h1 h2) b k hk
  · obtain ⟨k, hk⟩ := h _ _ _ (sat_am D)
    have hk : word (iA D) (iB D) l = k * word (iA D) (iB D) l' * k⁻¹ := hk
    rw [hk, conj_pow] at hxn
    have h5 : word (iA D) (iB D) l' ^ n = 1 := by simpa [mul_inv_eq_one] using hxn
    have h6 : ∀ n, word (iA D) (iB D) l' ^ n =
        word (iA D) (iB D) (List.replicate n l').flatten := by
      intro n
      induction n with
      | zero => simp [word]
      | succ n ih => rw [pow_succ', ih, List.replicate_succ, List.flatten_cons, word_append]
    rw [h6] at h5
    refine word_ne_one h1 h2 (l := (List.replicate n l').flatten) ?_ ?_ h5
    · simp [List.flatten_eq_nil_iff, List.mem_replicate, hn.ne', h3]
    · intro x hx
      obtain ⟨m, hm, hx⟩ := List.mem_flatten.mp hx
      rw [List.eq_of_mem_replicate hm] at hx
      exact h4 x hx

/-! ### Monsters -/

section Monster

variable {G : Type} [Group G]

/-- A generating conjugate can be written with a conjugator outside a given proper subgroup. -/
private lemma exists_conjugator {a g : G} {H : Subgroup G} (h : H ≠ ⊤)
    (hg : Subgroup.closure {a, g * a * g⁻¹} = ⊤) : ∃ u ∉ H, g * a * g⁻¹ = u⁻¹ * a * u := by
  by_cases h1 : g⁻¹ ∈ H
  · refine ⟨a * g⁻¹, fun h2 => h (top_unique ?_), by group⟩
    have h3 : a ∈ H := by simpa using mul_mem h2 (inv_mem h1)
    have h4 : g ∈ H := by simpa using inv_mem h1
    rw [← hg, Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact h3
    · exact mul_mem (mul_mem h4 h3) h1
  · exact ⟨g⁻¹, h1, by group⟩

/-- A nonabelian torsion-free group in which every nontrivial element generates the group together
with one of its conjugates is a monster of the second kind. -/
private lemma monster_of_conjugates (hG : ∃ x y : G, x * y ≠ y * x)
    (tf : ∀ x : G, x ≠ 1 → ¬ IsOfFinOrder x)
    (hc : ∀ a : G, a ≠ 1 → ∃ g, Subgroup.closure {a, g * a * g⁻¹} = ⊤) : IsMonsterSecondKind G := by
  -- the centre is trivial
  have cen : ∀ z : G, (∀ g, g * z = z * g) → z = 1 := by
    intro z hz
    by_contra h
    obtain ⟨g, hg⟩ := hc z h
    have e : g * z * g⁻¹ = z := by rw [hz g]; group
    rw [e, Set.pair_eq_singleton, ← Subgroup.zpowers_eq_closure] at hg
    obtain ⟨x, y, hxy⟩ := hG
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top x)
    obtain ⟨n, rfl⟩ := Subgroup.mem_zpowers_iff.mp (hg ▸ Subgroup.mem_top y)
    exact hxy (by rw [← zpow_add, ← zpow_add, add_comm])
  constructor
  · obtain ⟨x, y, hxy⟩ := hG
    refine ⟨x, fun h => ?_⟩
    have hx : x ≠ 1 := by rintro rfl; simp at hxy
    have h0 : orderOf x = 0 := orderOf_eq_zero (tf x hx)
    simp [h0] at h
  · intro a ha H hH
    have ha1 : a ≠ 1 := by rintro rfl; simp at ha
    obtain ⟨g, hg⟩ := hc a ha1
    have e : ∀ n : ℕ, a ^ n * g * a * (a ^ n * g)⁻¹ = a ^ n * (g * a * g⁻¹) * (a ^ n)⁻¹ :=
      fun n => by group
    have gen : ∀ n : ℕ, Subgroup.closure {a, a ^ n * g * a * (a ^ n * g)⁻¹} = ⊤ := by
      intro n
      refine top_unique ?_
      rw [← hg, Subgroup.closure_le]
      have h1 : a ∈ Subgroup.closure {a, a ^ n * g * a * (a ^ n * g)⁻¹} :=
        Subgroup.subset_closure (.inl rfl)
      rintro _ (rfl | rfl)
      · exact h1
      · have h2 : a ^ n * g * a * (a ^ n * g)⁻¹ ∈
            Subgroup.closure {a, a ^ n * g * a * (a ^ n * g)⁻¹} :=
          Subgroup.subset_closure (.inr rfl)
        have h3 := mul_mem (mul_mem (inv_mem (pow_mem h1 n)) h2) (pow_mem h1 n)
        have e' : (a ^ n)⁻¹ * (a ^ n * g * a * (a ^ n * g)⁻¹) * a ^ n = g * a * g⁻¹ := by group
        rwa [e'] at h3
    refine Set.infinite_of_injective_forall_mem (f := fun n : ℕ => a ^ n * g * a * (a ^ n * g)⁻¹)
      ?_ fun n => ?_
    · -- equal conjugates give a central power of `a`
      have key : ∀ m k : ℕ, a ^ m * g * a * (a ^ m * g)⁻¹ =
          a ^ (m + k) * g * a * (a ^ (m + k) * g)⁻¹ → k = 0 := by
        intro m k h
        rw [e, e, pow_add] at h
        have h1 : a ^ k * (g * a * g⁻¹) = g * a * g⁻¹ * a ^ k := by
          have : g * a * g⁻¹ = a ^ k * (g * a * g⁻¹) * (a ^ k)⁻¹ := by
            have h2 := congrArg (fun x => (a ^ m)⁻¹ * x * a ^ m) h
            calc _ = (a ^ m)⁻¹ * (a ^ m * (g * a * g⁻¹) * (a ^ m)⁻¹) * a ^ m := by group
              _ = _ := h2
              _ = _ := by group
          nth_rewrite 2 [this]; group
        have h2 : a ^ k = 1 := by
          refine cen _ fun x => ?_
          have h3 : x ∈ Subgroup.centralizer {a ^ k} := by
            have : Subgroup.closure {a, g * a * g⁻¹} ≤ Subgroup.centralizer {a ^ k} := by
              rw [Subgroup.closure_le]
              intro v hv
              rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
              rcases hv with hv | hv
              · rw [hv]; exact (pow_succ' a k).symm.trans (pow_succ a k)
              · rw [hv]; exact h1.symm
            exact this (hg ▸ Subgroup.mem_top x)
          rwa [Subgroup.mem_centralizer_singleton_iff] at h3
        by_contra hk
        exact tf a ha1 (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, by omega, h2⟩)
      intro m n h
      rcases le_total m n with h1 | h1
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
        have := key m k h; omega
      · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h1
        have := key n k h.symm; omega
    · obtain ⟨u, hu, hu'⟩ := exists_conjugator hH (gen n)
      exact ⟨u, hu, hu', gen n⟩

end Monster

@[expose] public section

/-- Kourovka 6.64(b) (V. P. Shunkov): there is a torsion-free monster of the second kind. -/
def existsTorsionFreeMonsterSecondKind : Prop :=
  ∃ (G : Type) (_ : Group G), IsMonsterSecondKind G ∧ ∀ x : G, x ≠ 1 → ¬ IsOfFinOrder x

/--
Resolved true: the Kourovka Archive answers 6.64 "Yes, such monsters exist, in both cases", citing
Olshanskii's book (1991); in particular some monster of the second kind is torsion-free. Source: E.
I. Khukhro and V. D. Mazurov (eds.), Unsolved Problems in Group Theory: The Kourovka Notebook, 21st
issue, arXiv:1401.0300v49 (2026), Archive of Solved Problems, Problem 6.64 (V. P. Shunkov);
resolution: A. Yu. Olshanskii, The geometry of defining relations in groups, Kluwer, Dordrecht,
1991, Kourovka Archive, Problem 6.64: Yes, such monsters exist, in both cases (Olshanskii),
https://arxiv.org/abs/1401.0300v49.
-/
public theorem existsTorsionFreeMonsterSecondKind_holds : existsTorsionFreeMonsterSecondKind := by
  obtain ⟨D, h1, h2, h3⟩ := exists_limit
  have tf := am_torsionFree h1 h2
  refine ⟨Am D, inferInstance, monster_of_conjugates ?_ tf ?_, tf⟩
  · refine ⟨iA D d₁, iA D d₂, fun h => ?_⟩
    rw [← _root_.map_mul, ← _root_.map_mul] at h
    have := eq_of_commute_of_of (iA_injective h1 h2 h)
    simp at this
  intro w hw
  obtain ⟨l, rfl⟩ := exists_word D w
  obtain ⟨⟨h4, h5⟩, h6⟩ := h3 (Am D) (iA D) (iB D) (sat_am D)
  obtain ⟨y, z, h7, h8⟩ := (h6 l).resolve_left hw
  set w := word (iA D) (iB D) l
  set W := Subgroup.closure {y * w * y⁻¹, z * w * z⁻¹} with hW
  have h9 : Subgroup.closure {iA D d₁, iB D d₁} ≤ W := by
    rw [Subgroup.closure_le]
    rintro _ (rfl | rfl)
    · exact h7
    · exact h8
  have full : ∀ i : F →* Am D, i d₁ ∈ W → i d₂ ∈ W → ∀ a, i a ∈ W := by
    intro i hi hi' a
    have : (⊤ : Subgroup F) ≤ W.comap i := by
      rw [← FreeGroup.closure_range_of, Subgroup.closure_le]
      rintro _ ⟨(_ | _), rfl⟩
      · exact hi'
      · exact hi
    exact this (Subgroup.mem_top a)
  have hA := full (iA D) h7 (h9 h4)
  have hB := full (iB D) h8 (h9 h5)
  have top : W = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro x
    obtain ⟨l', rfl⟩ := exists_word D x
    refine Subgroup.list_prod_mem _ fun u hu => ?_
    obtain ⟨v, -, rfl⟩ := List.mem_map.mp hu
    exact mul_mem (hA _) (hB _)
  refine ⟨y⁻¹ * z, ?_⟩
  have h10 := congrArg (Subgroup.map (MulAut.conj y⁻¹).toMonoidHom) top
  rw [hW, MonoidHom.map_closure, Set.image_pair,
    Subgroup.map_top_of_surjective _ (MulAut.conj y⁻¹).surjective] at h10
  rw [← h10]
  congr 2
  · simp [mul_assoc]
  · simp [mul_assoc]

end

end MathlibExt.GroupTheory.MonsterSecondKindExistenceKourovka6Problem64Wanted
