/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Enlargement
import Mathlib.Tactic

/-!
# Matching two words in a further amalgam

Suppose the first projection of the matched subgroup is injective with
malnormal image. In a countable group with a block system the two words can
then be made conjugate by a central element of the enlarged first block.
The center of a second block maps into the corresponding enlarged center
if the second block meets every conjugate of the projected subgroup only
in the identity or is conjugate to the first block. We construct the paths for the individual
letters and verify these hypotheses in the preliminary extension at one of
two distinct blocks. The conjugacy puts any prescribed element of the
original countable group in the join of the enlarged centers.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks

namespace Matching

variable {H : Type} [Group H] {A W : Subgroup H} (x y : H)

/-- The first projection on the matched subgroup. -/
public abbrev proj (A : Subgroup H) :=
  (MonoidHom.fst H (Target A)).comp (paired A x y).subtype

/-- The image of the first projection consists of the words in the subgroup and
the two specified elements. -/
public theorem proj_range (A : Subgroup H) : (proj x y A).range = words A.subtype x y := by
  rw [proj, MonoidHom.range_comp, Subgroup.range_subtype]
  exact map_words (MonoidHom.fst H (Target A)) (A.subtype.prod (embed A))
    (x, b A) (y, t A * b A * (t A)⁻¹)

-- Apply Function.Injective.countable to the additive coordinates.
private lemma cyclic_countable : Countable Directions.Cyclic :=
  (Multiplicative.toAdd (α := ℤ)).injective.countable

private theorem realize [Countable H] (s : System H) (ha : Block A) (hw : Block W)
    (hi : Function.Injective (proj x y A)) (hm : Malnormal (words A.subtype x y))
    (hr : GroupTheory.Kurosh.ConjTrivial W (words A.subtype x y) ∨
      ∃ r : H, W = A.map (MulAut.conj r).toMonoidHom) :
    ∃ (K : Type) (_ : Group K), Countable K ∧ System K ∧
      ∃ (f : H →* K) (M N : Subgroup K), Function.Injective f ∧ Block M ∧ Block N ∧
        Carries f A M ∧ Carries f W N ∧ ∃ c ∈ Z M, f y = c * f x * c⁻¹ := by
  let l := proj x y A
  let r := (MonoidHom.snd H (Target A)).comp (paired A x y).subtype
  let f := Amalgam.left l r
  let g := Amalgam.right l r
  have hi' := snd_inj A x y
  have hml : Malnormal l.range := by rw [show l.range = _ from proj_range x y A]; exact hm
  let _ : Countable Directions.Cyclic := cyclic_countable
  let _ : Countable (Target A) :=
    Amalgam.countable (1 : Unit →* A × Directions.Cyclic) (1 : Unit →* Directions.Cyclic)
  have st : System (Target A) :=
    free_system (Directions.prod_system s ha) Directions.cyclic_system
  have hj : Block (enter A).range := by
    rw [MonoidHom.range_eq_map]
    exact free_block Directions.Cyclic ⟨ha.subtype.prod, malnormal_top⟩
  have hg : Block (((enter A).range).map g) :=
    hj.map (Amalgam.right_inj hi hi') (Amalgam.right_mal hi hi' hml)
  let j := g.comp (enter A)
  have hj' : Block j.range := by rw [show j = _ from rfl, MonoidHom.range_comp]; exact hg
  have he (p : H × Target A) (hp : p ∈ paired A x y) : f p.1 = g p.2 :=
    Amalgam.glue l r ⟨p, hp⟩
  have hbase (a : A) : f a = j (a, 1) :=
    he _ (base_mem (A.subtype.prod (embed A)) (x, b A) (y, t A * b A * (t A)⁻¹) a)
  obtain ⟨hc, ht⟩ := Directions.carries_prod A f j hbase
  obtain ⟨N, hn, hn'⟩ : ∃ N, Block N ∧ Carries f W N := by
    rcases hr with h | ⟨u, hu⟩
    · rw [← proj_range] at h
      exact ⟨_, CosetTree.left_block (Amalgam.injective hi hi') hw h, carries_map f W⟩
    · rw [hu]
      exact ⟨_, hj'.conj (f u), hc.conj u⟩
  refine ⟨Amalgam.Product l r, inferInstance, Amalgam.countable l r,
    Amalgam.system hi hi' hml s st, f, _, N, Amalgam.left_inj hi hi', hj', hn,
    hc, hn', g (t A), ht, ?_⟩
  obtain ⟨hx, hy⟩ := pair_mem (A.subtype.prod (embed A)) (x, b A) (y, t A * b A * (t A)⁻¹)
  have hx' : f x = g (b A) := he _ hx
  have hy' : f y = g (t A * b A * (t A)⁻¹) := he _ hy
  rw [hx', hy', map_mul, map_mul, map_inv]

end Matching

namespace Directions

variable {G : Type} [Group G] {B : Subgroup G} {a y : G} (ha : a ∉ B) (hy : y ∉ B)

private def selected : Letters B where
  outer i := if i < 0 then a⁻¹ else a
  inner i := if i = 2 then y else if i = -2 then y⁻¹ else if i < 0 then a⁻¹ else a
  out i := by split <;> simp [ha]
  inside i := by split_ifs <;> simp [ha, hy]

private lemma inverse_mark {X : Type} [Group X] (c d e : X) (k : ℤ) :
    (mark c d e k)⁻¹ = mark c d⁻¹ e⁻¹ (-k) := by
  simp [mark, mul_assoc]

local notation "H" => Stage B
local notation "F" => selected ha hy
local notation "m₁" => marker F 1
local notation "m₂" => marker F 2

variable {A : Subgroup (Stage B)} (hb : Block B) (hn : Near B A)

include hn in
private theorem letter_path (J : Subgroup H) (x : H) (p : ℤ)
    (h : Matching.letter A.subtype m₁ m₂ x p) :
    ∃ u : Trace.Segment (geometry F hb) J x p p, p ≠ 0 → u.Active := by
  have pos (k : ℤ) (hk : k ≠ 0) (hk' : -2 ≤ k ∧ k ≤ 2) :
      ∃ u : Trace.Segment (geometry F hb) J (marker F k) k k, k ≠ 0 → u.Active := by
    obtain ⟨s, hs⟩ := active F hb J k hk hk'
    exact ⟨s, fun _ ↦ hs⟩
  have e1 : m₁⁻¹ = marker F (-1) := by
    simp [marker, selected, inverse_mark]
  have e2 : m₂⁻¹ = marker F (-2) := by
    simp [marker, selected, inverse_mark]
  rcases h with ⟨rfl, d, hd, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · obtain ⟨s⟩ := short F hb hn J d.property (fun e ↦ hd (Subtype.ext e))
    exact ⟨s, fun h ↦ (h rfl).elim⟩
  · exact pos 1 (by decide) (by decide)
  · rw [e1]
    exact pos (-1) (by decide) (by decide)
  · exact pos 2 (by decide) (by decide)
  · rw [e2]
    exact pos (-2) (by decide) (by decide)

include hb hn in
private theorem projection : Function.Injective (Matching.proj m₁ m₂ A) := by
  apply (injective_iff_map_eq_one _).mpr
  intro p hp
  apply Subtype.ext
  by_contra h
  let f := MonoidHom.fst H (Matching.Target A)
  apply Spelling.faithful (M := geometry F hb) (J := ⊤)
    (Matching.rules (A.subtype.prod (Matching.embed A)) (m₁, Matching.b A)
      (m₂, Matching.t A * Matching.b A * (Matching.t A)⁻¹)) f _ p.property h hp
  exact fun x k hx ↦ ⟨Subgroup.mem_top _, letter_path ha hy hb hn ⊤ _ k
    (Matching.map_letter f hx)⟩

local notation "J" => Matching.words A.subtype m₁ m₂

include hn in
private theorem alternatives :
    ∀ x ∈ J, x ≠ 1 → ∃ r ∈ J, r⁻¹ * x * r ∈ A ∨
      Trace.Marked (geometry F hb) J (r⁻¹ * x * r) := by
  refine Spelling.decompose (Matching.rules A.subtype m₁ m₂) (geometry F hb) A ?_
    (letter_path ha hy hb hn J)
  intro x hx
  rcases hx with ⟨_, d, _, rfl⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩ | ⟨he, _⟩
  · exact d.property
  all_goals contradiction

include hb hn in
private theorem separate (hA : Block A) :
    GroupTheory.Kurosh.ConjTrivial (aux B).range J ∨
      ∃ r : H, (aux B).range = A.map (MulAut.conj r).toMonoidHom := by
  apply or_iff_not_imp_left.mpr
  intro h
  unfold GroupTheory.Kurosh.ConjTrivial at h
  push Not at h
  obtain ⟨r, d, hd, hr, hne⟩ := h
  obtain ⟨c, _, hc | hc⟩ := alternatives ha hy hb hn _ hr (by
    intro e
    apply hne
    simpa [mul_assoc] using congrArg (fun x ↦ r * x * r⁻¹) e)
  · exact ⟨r * c, (right_block hb).eq_conj hA hd hne (by simpa [mul_assoc] using hc)⟩
  · obtain ⟨p, rfl⟩ := hd
    apply (marked_moves F hb hc (c⁻¹ • r⁻¹ • w B) ?_).elim
    simp only [mul_smul, smul_inv_smul, fix_w]

include hb hn in
private theorem match_markers [Countable G] (s : System G) (hA : Block A) :
    ∃ (K : Type) (_ : Group K), Countable K ∧ System K ∧
      ∃ (f : H →* K) (M N : Subgroup K), Function.Injective f ∧ Block M ∧ Block N ∧
        Carries f A M ∧ Carries f (aux B).range N ∧ ∃ c ∈ Z M, f m₂ = c * f m₁ * c⁻¹ := by
  let _ : Countable Cyclic := Matching.cyclic_countable
  let _ : Countable H := Amalgam.countable B.subtype (MonoidHom.inl B Cyclic)
  obtain ⟨v, _, hv⟩ := hn.1
  have hm : Malnormal J := Trace.malnormal (geometry F hb) A
    (fun x hx ↦ Matching.base_mem A.subtype m₁ m₂ ⟨x, hx⟩) hA.mal v hv
    (alternatives ha hy hb hn)
  exact Matching.realize m₁ m₂ (system s hb) hA (right_block hb)
    (projection ha hy hb hn) hm (separate ha hy hb hn hA)

private theorem extract {K : Type} [Group K] (N : Subgroup K) {b t d e : K}
    (hb : b ∈ N) (ht : t ∈ N) (hd : d ∈ N)
    (h : mark b d e 2 = t * mark b d d 1 * t⁻¹) : e ∈ N := by
  have hp (k : ℤ) := N.zpow_mem hb k
  have hm : mark b d e 2 ∈ N := by
    rw [h]
    refine N.mul_mem (N.mul_mem ht ?_) (N.inv_mem ht)
    unfold mark
    repeat' first | apply N.mul_mem | exact hd | apply hp
  unfold mark at hm
  rwa [N.mul_mem_cancel_right (hp _), N.mul_mem_cancel_right hd,
    N.mul_mem_cancel_right (hp _),
    N.mul_mem_cancel_left (N.mul_mem (N.mul_mem (hp _) hd) (hp _))] at hm

private theorem middle (x : G) (h : a ∉ B) :
    ∃ d ∉ B, ∀ N : Subgroup G, a ∈ N → d ∈ N → x ∈ N := by
  by_cases hx : x ∈ B
  · exact ⟨a * x, fun e ↦ h ((B.mul_mem_cancel_right hx).mp e),
      fun N hn ↦ (N.mul_mem_cancel_left hn).mp⟩
  · exact ⟨x, hx, fun _ _ h' ↦ h'⟩

end Directions

/-- In a countable group with a system, given distinct blocks and an element,
there is an embedding into another countable group with a system that carries
both blocks and their centers into blocks and their centers, with the image of
the element in the join of the two new centers. -/
public theorem System.force {G : Type} [Group G] [Countable G] (s : System G)
    {A B : Subgroup G} (ha : Block A) (hb : Block B) (hne : A ≠ B) (x : G) :
    ∃ (K : Type) (_ : Group K), Countable K ∧ System K ∧
      ∃ (f : G →* K) (M N : Subgroup K), Function.Injective f ∧ Block M ∧ Block N ∧
        Carries f A M ∧ Carries f B N ∧ f x ∈ Z M ⊔ Z N := by
  obtain ⟨a, hac, ha1⟩ := ha.center
  have hout : a ∉ B := fun h ↦ hne (ha.unique hb (mem_Z.mp hac).1 h ha1)
  obtain ⟨y, hy, hxy⟩ := Directions.middle x hout
  obtain ⟨L, hl, hn, hA⟩ := Directions.prepare ha hb hne
  obtain ⟨K, gK, ck, sk, f, M, N, hf, hm, hn', hL, hw, t, ht, he⟩ :=
    Directions.match_markers hout hy hb hn s hl
  obtain ⟨hB, hz⟩ := Directions.carries_prod B (Directions.incl B) (Directions.aux B)
    (Directions.glue B)
  let j := f.comp (Directions.incl B)
  have hM : Carries j A M := hA.trans hL
  refine ⟨K, gK, ck, sk, j, M, N, hf.comp (Directions.incl_inj B), hm, hn', hM,
    hB.trans hw, ?_⟩
  have hd : j a ∈ Z M ⊔ Z N := (show Z M ≤ Z M ⊔ Z N from le_sup_left) (hM.2 _ hac)
  apply hxy ((Z M ⊔ Z N).comap j) hd
  apply Directions.extract (Z M ⊔ Z N) (b := f (Directions.z B)) (t := t) (d := j a)
    ((show Z N ≤ Z M ⊔ Z N from le_sup_right) (hw.2 _ hz))
    ((show Z M ≤ Z M ⊔ Z N from le_sup_left) ht) hd
  simpa [Directions.marker, Directions.selected, Directions.mark, j] using he

end MathlibExt.GroupTheory.CentralizerBlocks
