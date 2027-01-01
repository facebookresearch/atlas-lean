/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Blocks
public import MathlibExt.GroupTheory.CentralizerBlocks.Line
public import MathlibExt.GroupTheory.KuroshRank
import Mathlib.Tactic.Group

/-!
# One-sided amalgamation of groups covered by blocks

Suppose both factors have systems, both base maps are injective, and the
image in the left factor is malnormal. A nonidentity element fixes at most
one right vertex. If it fixes a left vertex but no right vertex, the block
through it at that vertex has the same property off the identity. Elements
without fixed vertices translate lines. The absence of involutions rules out
reflections and makes the groups of translations on these lines malnormal.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.CosetTree

variable {D : Type} [Group D] {G : Bool → Type} [∀ i, Group (G i)] {φ : ∀ i, D →* G i}

local notation "P" => Monoid.PushoutI φ
local notation "inc" => Monoid.PushoutI.of (φ := φ)
local notation "V" => Vertex φ
local notation "T" => graph φ

/-- The vertex represented by the identity in the specified factor. -/
@[expose] public def root (φ : ∀ i, D →* G i) (i : Bool) : Vertex φ := point φ i 1

/-- The stabilizer of a distinguished vertex is its factor image. -/
public theorem fixes_root {x : P} {i : Bool} :
    x • root φ i = root φ i ↔ x ∈ (inc i).range := by
  simp only [root, fixes_point, inv_one, one_mul, mul_one]

/-- An element of one factor fixes the other distinguished vertex exactly when
it comes from the base, assuming both maps inject. -/
public theorem across_iff (hφ : ∀ i, Function.Injective (φ i)) {i j : Bool}
    (hij : i ≠ j) {x : G i} : inc i x • root φ j = root φ j ↔ x ∈ (φ i).range := by
  rw [fixes_root]
  constructor
  · intro h
    have h' : inc i x ∈ (Monoid.PushoutI.base φ).range := by
      rw [← Monoid.PushoutI.inf_of_range_eq_base_range hφ hij]
      exact ⟨⟨x, rfl⟩, h⟩
    obtain ⟨d, hd⟩ := h'
    exact ⟨d, Monoid.PushoutI.of_injective hφ i
      ((Monoid.PushoutI.of_apply_eq_base φ i d).trans hd)⟩
  · rintro ⟨d, rfl⟩
    exact ⟨φ j d, by rw [Monoid.PushoutI.of_apply_eq_base, Monoid.PushoutI.of_apply_eq_base]⟩

private lemma vertex_rep {v : V} {i : Bool} (hv : v.side = i) :
    ∃ g : P, g • root φ i = v := by
  obtain ⟨j, v⟩ := v
  change j = i at hv
  subst j
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective v
  exact ⟨g, by simp only [root, smul_point, mul_one]; rfl⟩

private lemma fixed_next (hφ : ∀ i, Function.Injective (φ i)) {g : P} {u v : V}
    (hu : g • u = u) (hv : g • v = v) (hne : u ≠ v) :
    ∃ w : V, (T).Adj u w ∧ g • w = w ∧
      (u.side = v.side → ∃ z : V, (T).Adj w z ∧ g • z = z ∧ u ≠ z) := by
  have ht := isTree hφ
  obtain ⟨p, hp⟩ := ht.connected.exists_walk_length_eq_dist u v
  have hn : p.length ≠ 0 := fun e ↦ hne (ht.connected.dist_eq_zero_iff.mp (hp.symm.trans e))
  have hpath := p.isPath_of_length_eq_dist hp
  have hf (n : ℕ) : g • p.getVert n = p.getVert n :=
    Line.fixes_path ht (translation g) hu hv hpath n
  refine ⟨p.getVert 1, ?_, hf _, ?_⟩
  · simpa using p.adj_getVert_succ (i := 0) (by omega)
  intro he
  have hn' : p.length ≠ 1 := fun e ↦
    (SimpleGraph.dist_eq_one_iff_adj.mp (hp.symm.trans e)).1 he
  refine ⟨p.getVert 2, p.adj_getVert_succ (i := 1) (by omega), hf _, ?_⟩
  intro hx
  have e := hpath.getVert_injOn (show 0 ≤ p.length by omega)
    (show 2 ≤ p.length by omega) ((p.getVert_zero).trans hx)
  omega

variable (hφ : ∀ i, Function.Injective (φ i)) (hm : Malnormal (φ false).range)

include hφ hm in
/-- With injective base maps and malnormal left base image, a nonidentity
element cannot fix two distinct right vertices. -/
public theorem unique_right {x : P} (hn : x ≠ 1) {u v : V}
    (hs : u.side = true) (hs' : v.side = true) (hu : x • u = u) (hv : x • v = v) :
    u = v := by
  by_contra he
  obtain ⟨w, hw, hw', hz⟩ := fixed_next hφ hu hv he
  obtain ⟨z, h, h', hd⟩ := hz (hs.trans hs'.symm)
  have hwf : w.side = false := Bool.eq_false_iff.mpr (fun e ↦ hw.1 (hs.trans e.symm))
  exact hn (free_turn hφ (by rw [hwf]; exact hm) hw.symm h hd hu hw' h')

include hφ hm in
/-- With injective base maps and malnormal left base image, the image of the
right factor is malnormal in the pushout. -/
public theorem right_mal : Malnormal (inc true).range := by
  intro a x hn hx hy
  have h : x • (a⁻¹ • root φ true) = a⁻¹ • root φ true := by
    apply (MulAction.injective a)
    dsimp only
    rw [smul_inv_smul, ← mul_smul, ← mul_smul, fixes_root.mpr hy]
  rw [fixes_root.symm]
  exact inv_smul_eq_iff.mp (unique_right hφ hm hn rfl (side_smul _ _) (fixes_root.mpr hx) h).symm
    |>.symm

include hφ hm in
private lemma line_free {x : P} (u : Line T (x • ·)) {a : P}
    (h : ∀ i, a • u.v i = u.v i) : a = 1 := by
  obtain ⟨i, hi⟩ : ∃ i, (u.v i).side = false := by
    rcases Bool.eq_false_or_eq_true (u.v 0).side with e | e
    · exact ⟨0 + 1, Bool.eq_false_iff.mpr fun e' ↦ (u.adj 0).1 (e.trans e'.symm)⟩
    · exact ⟨0, e⟩
  have had := u.adj (i - 1)
  rw [sub_add_cancel] at had
  exact free_turn hφ (by rw [hi]; exact hm) had.symm (u.adj i) (u.straight i) (h _) (h _) (h _)

include hφ hm in
private theorem line_block (ho : ∀ a : P, a * a = 1 → a = 1)
    {x : P} (hn : x ≠ 1) (u : Line T (x • ·)) : Block u.shifts := by
  refine ⟨shape_of_comm (M := u.shifts) ⟨u.k, u.period⟩ hn ?_, ?_⟩
  · rintro a ⟨j, hj⟩ b ⟨k, hk⟩
    apply inv_mul_eq_one.mp
    apply line_free hφ hm u
    intro i
    rw [mul_smul, inv_smul_eq_iff, mul_smul, mul_smul, hj, hk, hk, hj, add_right_comm]
  · rintro a y hy ⟨d, hd⟩ ⟨e, he⟩
    have hd' : d ≠ 0 := fun h ↦ hy (line_free hφ hm u (by simpa [h] using hd))
    have he' : e ≠ 0 := by
      intro h
      have h' : a * y * a⁻¹ = 1 := line_free hφ hm u (by simpa [h] using he)
      exact hy (by simpa [mul_assoc] using congrArg (fun z ↦ a⁻¹ * z * a) h')
    rcases u.shift_or_reflect (isTree hφ) smul_adj
      (fun g ↦ (translation g).dist_eq) hd' he' hd he with h | ⟨j, hj⟩
    · exact h
    · have h : a * a = 1 := by
        apply line_free hφ hm u
        intro i
        rw [mul_smul, hj, hj, sub_sub_cancel]
      rw [ho a h]
      exact u.shifts.one_mem

include hφ in
private theorem axis {g : P} (hn : ∀ v : V, g • v ≠ v) : Nonempty (Line T (g • ·)) :=
  Line.exists_of_moves (isTree hφ) smul_adj hn (fun _ h ↦ h.1 rfl)

include hφ in
private theorem odd (s : ∀ i, System (G i)) (g : P) (hg : g * g = 1) : g = 1 := by
  by_cases h : ∃ v : V, g • v = v
  · obtain ⟨v, hv⟩ := h
    obtain ⟨a, ha⟩ := vertex_rep (v := v) rfl
    rw [← ha, root, smul_point, mul_one] at hv
    obtain ⟨b, hb⟩ := fixes_point.mp hv
    have he : b * b = 1 := by
      apply Monoid.PushoutI.of_injective hφ v.side
      rw [map_mul, hb, map_one]
      calc
        _ = a⁻¹ * (g * g) * a := by group
        _ = 1 := by rw [hg]; group
    rw [(s _).odd b he, map_one] at hb
    exact (by simpa [mul_assoc] using congrArg (fun z ↦ a * z * a⁻¹) hb.symm)
  · obtain ⟨u⟩ := axis hφ (not_exists.mp h)
    exact (u.sq_ne_one (isTree hφ) hg).elim

include hφ in
/-- Assume injective base maps. A left-factor element fixes a right vertex
exactly when it is conjugate inside the left factor into the base image. -/
public theorem fixed_right_iff {x : G false} :
    (∃ v : V, v.side = true ∧ inc false x • v = v) ↔
      ∃ r : G false, r⁻¹ * x * r ∈ (φ false).range := by
  have h (r : G false) : inc false x • (inc false r • root φ true) =
      inc false r • root φ true ↔ r⁻¹ * x * r ∈ (φ false).range := by
    rw [← across_iff hφ (j := true) (by decide), map_mul, map_mul, map_inv,
      mul_smul, mul_smul, inv_smul_eq_iff]
  constructor
  · rintro ⟨v, hv, he⟩
    have hf : inc false x • root φ false = root φ false := fixes_root.mpr ⟨x, rfl⟩
    obtain ⟨w, hw, hw', _⟩ := fixed_next hφ hf he (by
      intro e
      exact Bool.false_ne_true ((congrArg Vertex.side e).trans hv))
    have ht : w.side = true := Bool.eq_true_of_not_eq_false fun e ↦ hw.1 e.symm
    obtain ⟨_, p, hp, hp'⟩ := hw
    have hp0 : p • root φ false = root φ false := by
      rw [root, smul_point, mul_one]
      exact hp
    obtain ⟨r, rfl⟩ := fixes_root.mp hp0
    rw [ht] at hp'
    exact ⟨r, (h r).mp (by rw [root, smul_point, mul_one, hp', hw'])⟩
  · rintro ⟨r, hr⟩
    exact ⟨_, rfl, (h r).mpr hr⟩

include hφ in
/-- With injective maps, if a block of the left factor meets each conjugate of the
left base image only in the identity, its image is a block in the pushout. -/
public theorem left_block {A : Subgroup (G false)} (h : Block A)
    (ha : GroupTheory.Kurosh.ConjTrivial A (φ false).range) : Block (A.map (inc false)) := by
  have hi := Monoid.PushoutI.of_injective hφ false
  refine ⟨h.toShape.map hi, ?_⟩
  rintro a _ hn ⟨x, hx, rfl⟩ hy
  have hf : inc false x • root φ false = root φ false := fixes_root.mpr ⟨x, rfl⟩
  have hf' : inc false x • (a⁻¹ • root φ false) = a⁻¹ • root φ false := by
    rw [eq_comm, inv_smul_eq_iff, ← mul_smul, ← mul_smul, eq_comm, fixes_root]
    exact Subgroup.map_le_range _ _ hy
  have he : root φ false = a⁻¹ • root φ false := by
    by_contra e
    obtain ⟨w, hw, hw', _⟩ := fixed_next hφ hf hf' e
    have ht : w.side = true := Bool.eq_true_of_not_eq_false fun e ↦ hw.1 e.symm
    obtain ⟨r, hr⟩ := (fixed_right_iff hφ).mp ⟨w, ht, hw'⟩
    exact hn (by rw [ha r x hx hr, map_one])
  obtain ⟨r, rfl⟩ := fixes_root.mp (inv_smul_eq_iff.mp he.symm).symm
  obtain ⟨y, hy, he⟩ := hy
  rw [← map_inv, ← map_mul, ← map_mul] at he
  exact ⟨r, h.mal r x (fun e ↦ hn (by rw [e, map_one])) hx (by rwa [← hi he]), rfl⟩

include hφ hm in
private lemma avoids_of_no_fixed {A : Subgroup (G false)} (h : Block A)
    {x : G false} (hx : x ∈ A)
    (hn : ¬∃ v : V, v.side = true ∧ inc false x • v = v) :
    GroupTheory.Kurosh.ConjTrivial A (φ false).range := by
  intro r a ha hr
  by_contra he
  let f := (MulAut.conj r).toMonoidHom
  have hm' : Malnormal ((φ false).range.map f) :=
    hm.map (MulAut.conj r).injective (fun b _ _ _ _ ↦ (MulAut.conj r).surjective b)
  have hr' : a ∈ (φ false).range.map f :=
    ⟨_, hr, by change r * (r⁻¹ * a * r) * r⁻¹ = a; group⟩
  obtain ⟨b, hb, e⟩ := h.le_of_mem hm' ha hr' he hx
  apply hn
  apply (fixed_right_iff hφ).mpr
  refine ⟨r, ?_⟩
  rw [← e, show f b = r * b * r⁻¹ from rfl]
  simpa [mul_assoc] using hb

private lemma transport {i : Bool} {a x : P} (hn : x ≠ 1)
    (hf : x • (a • root φ i) = a • root φ i) (s : System (G i))
    (hb : ∀ A : Subgroup (G i), Block A → ∀ b ∈ A, inc i b = a⁻¹ * x * a →
      Block (A.map (inc i))) :
    ∃ M : Subgroup P, Block M ∧ x ∈ M := by
  rw [root, smul_point, mul_one] at hf
  obtain ⟨b, he⟩ := fixes_point.mp hf
  have he' : a * inc i b * a⁻¹ = x := by rw [he]; group
  obtain ⟨A, ha, h⟩ := s.cover b (fun e ↦ hn (by rw [← he', e, map_one]; group))
  exact ⟨_, (hb A ha b h he).conj a, _, ⟨b, h, rfl⟩, he'⟩

include hφ hm in
/-- If both factors have systems, both maps inject, and the left base image is
malnormal, the amalgamated product has a system. -/
public theorem system (s : ∀ i, System (G i)) : System P := by
  refine ⟨odd hφ s, ?_⟩
  intro x hx
  by_cases hr : ∃ v : V, v.side = true ∧ x • v = v
  · obtain ⟨v, hv, he⟩ := hr
    obtain ⟨a, ha⟩ := vertex_rep hv
    rw [← ha] at he
    exact transport hx he (s true) fun _ h _ _ _ ↦
      h.map (Monoid.PushoutI.of_injective hφ true) (right_mal hφ hm)
  by_cases hl : ∃ v : V, x • v = v
  · obtain ⟨v, he⟩ := hl
    have hv : v.side = false := Bool.eq_false_iff.mpr fun e ↦ hr ⟨v, e, he⟩
    obtain ⟨a, ha⟩ := vertex_rep hv
    rw [← ha] at he
    apply transport hx he (s false)
    intro A h b hb e
    apply left_block hφ h
    apply avoids_of_no_fixed hφ hm h hb
    rintro ⟨w, hw, hw'⟩
    apply hr
    refine ⟨a • w, hw, ?_⟩
    rwa [e, mul_smul, mul_smul, inv_smul_eq_iff] at hw'
  · obtain ⟨u⟩ := axis hφ (not_exists.mp hl)
    exact ⟨u.shifts, line_block hφ hm (odd hφ s) hx u, u.k, u.period⟩

end MathlibExt.GroupTheory.CentralizerBlocks.CosetTree

namespace MathlibExt.GroupTheory.CentralizerBlocks.Amalgam

/-- The two factors, indexed from left to right by the Booleans. -/
public abbrev Pair (L R : Type) : Bool → Type
  | false => L
  | true => R

variable {D L R : Type} [Group D] [Group L] [Group R]

/-- At each index use the group structure of the corresponding factor. -/
public instance instGroupPair (i : Bool) : Group (Pair L R i) := by
  cases i
  · exact ‹Group L›
  · exact ‹Group R›

variable (l : D →* L) (r : D →* R)

/-- The two arrows with a common domain, as a diagram for the pushout. -/
public abbrev diagram : ∀ i, D →* Pair L R i
  | false => l
  | true => r

/-- Amalgamation over the specified maps. -/
public abbrev Product := Monoid.PushoutI (diagram l r)

/-- The map into the pushout from the left factor. -/
public abbrev left : L →* Product l r := Monoid.PushoutI.of (φ := diagram l r) false

/-- The map into the pushout from the right factor. -/
public abbrev right : R →* Product l r := Monoid.PushoutI.of (φ := diagram l r) true

/-- Both maps into the pushout agree on the common domain by
`Monoid.PushoutI.of_apply_eq_base`. -/
public theorem glue (d : D) : left l r (l d) = right l r (r d) :=
  (Monoid.PushoutI.of_apply_eq_base (diagram l r) false d).trans
    (Monoid.PushoutI.of_apply_eq_base (diagram l r) true d).symm

/-- A pushout of two countable groups is countable, by enumerating finite words. -/
public theorem countable [Countable L] [Countable R] : Countable (Product l r) := by
  let : ∀ i, Countable (Pair L R i) := by
    intro i
    cases i
    · exact ‹Countable L›
    · exact ‹Countable R›
  let f : (Σ i, Pair L R i) → Product l r := fun x ↦ Monoid.PushoutI.of x.1 x.2
  apply Function.Surjective.countable (f := fun w : List (Σ i, Pair L R i) ↦ (w.map f).prod)
  intro x
  induction x using Monoid.PushoutI.induction_on with
  | of i x => exact ⟨[⟨i, x⟩], by simp [f]⟩
  | base d => exact ⟨[⟨false, l d⟩], by
      simp only [List.map_singleton, List.prod_singleton]
      exact Monoid.PushoutI.of_apply_eq_base _ false d⟩
  | mul x y hx hy =>
    obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := hy
    exact ⟨a ++ b, by simp⟩

variable {l r} (hl : Function.Injective l) (hr : Function.Injective r)

include hl hr

/-- Injective arrows give a pointwise injective diagram. -/
public theorem injective : ∀ i, Function.Injective (diagram l r i)
  | false => hl
  | true => hr

/-- For injective arrows, the left map is injective by `Monoid.PushoutI.of_injective`. -/
public theorem left_inj : Function.Injective (left l r) :=
  Monoid.PushoutI.of_injective (injective hl hr) false

/-- For injective arrows, the right map is injective by `Monoid.PushoutI.of_injective`. -/
public theorem right_inj : Function.Injective (right l r) :=
  Monoid.PushoutI.of_injective (injective hl hr) true

/-- For injective arrows with malnormal left image, the right factor has
malnormal image by `CosetTree.right_mal`. -/
public theorem right_mal (hm : Malnormal l.range) : Malnormal (right l r).range :=
  CosetTree.right_mal (injective hl hr) hm

/-- For injective arrows with malnormal left image and systems on both factors,
the product has a system by `CosetTree.system`. -/
public theorem system (hm : Malnormal l.range) (sl : System L) (sr : System R) :
    System (Product l r) :=
  CosetTree.system (injective hl hr) hm (by
    intro i
    cases i
    · exact sl
    · exact sr)

end MathlibExt.GroupTheory.CentralizerBlocks.Amalgam
