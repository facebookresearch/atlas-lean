/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.FragmentedRay.Gates
public import Mathlib.GroupTheory.Perm.Support
public import Mathlib.GroupTheory.Index
public import Mathlib.GroupTheory.QuotientGroup.Basic

/-!
# Proper quotients of the fragmented ray group

Every nonidentity permutation moves infinitely many points, by recurrence of the visible sets.
Pack five displaced points into the fiber at zero. A double commutator now supplies all cycles
on a visible neighborhood of zero, hence on the entire ray by a finite cover. Modulo these
cycles the four matchings are commuting involutions, since we can choose their layers freely.
-/

@[expose] public section
noncomputable section
namespace FragmentedRay
open Equiv Finset

variable {S T : Set ℕ} {N : Subgroup rayGroup}

private def hor (j : Fin 4) (i : Fin 5) : rayGroup :=
  ⟨transport j i, Subgroup.subset_closure (Or.inl ⟨(j, i), rfl⟩)⟩

/-- Induction on the ray group by left multiplication, from `Subgroup.closure_induction_left`
and closure of `alphabet` under inverses. -/
private theorem letters {P : rayGroup → Prop} (one : P 1)
    (step : ∀ a g : rayGroup, a.val ∈ alphabet → P g → P (a * g)) (g : rayGroup) : P g := by
  exact Subgroup.closure_induction_left (s := alphabet) (p := fun x h => P ⟨x, h⟩) one
    (fun x hx y hy ih => step ⟨x, Subgroup.subset_closure hx⟩ ⟨y, hy⟩ hx ih)
    (fun x hx y hy ih => step ⟨x⁻¹, Subgroup.subset_closure (inv_mem hx)⟩ ⟨y, hy⟩ (inv_mem hx) ih)
    g.property

private theorem rotate (i j : Fin 5) : ∃ a b c, cycle a b c i = j := by
  have e : ∀ i j : Fin 5, ∃ c, cycle i j c i = j := by decide
  obtain ⟨c, hc⟩ := e i j
  exact ⟨i, j, c, hc⟩

private theorem slide (x : ℕ) (j : Fin 5) : ∃ g : rayGroup, g.val (x, j) = (0, j) ∧
    ∀ i : Fin 5, i ≠ j → g.val (0, i) = (0, i) := by
  induction x with
  | zero => exact ⟨1, rfl, fun _ _ => rfl⟩
  | succ x ih =>
    obtain ⟨g, e, f⟩ := ih
    obtain ⟨k, h⟩ := move_right x
    have t : move k (x + 1) = x := by rw [← h]; exact involutive k x
    refine ⟨g * hor k j, ?_, ?_⟩
    · simp [hor, transport, Perm.mul_apply, t, e]
    · intro i hi
      simp [hor, transport, Perm.mul_apply, hi, f i hi]

/-- The ray group is infinite: a single layer already has an infinite orbit. -/
theorem infinite_group : Infinite rayGroup := by
  choose f hf using fun x => slide x 0
  apply Infinite.of_injective f
  intro x y e
  have u := (hf x).1
  rw [e] at u
  exact congrArg Prod.fst ((f y).val.injective (u.trans (hf y).1.symm))

private def Sections (V : Set Point) := ∀ i : Fin 5, Visible {x : ℕ | (x, i) ∈ V}

private theorem sections (g : rayGroup) (V : Set Point) (hV : Sections V) :
    Sections (g.val ⁻¹' V) := by
  have letter (a : Perm Point) (ha : a ∈ alphabet) (U : Set Point) (hu : Sections U) :
      Sections (a ⁻¹' U) := by
    intro i
    rcases ha with ⟨⟨j, b⟩, rfl⟩ | ⟨⟨d, a, b, c⟩, rfl⟩
    · by_cases e : i = b
      · simpa [transport, e, Set.preimage] using (hu i).pull j
      · simpa [transport, e, Set.preimage] using hu i
    · let S : Set ℕ := if d then marked else Set.univ
      have hs : Visible S := by cases d <;> first | exact Visible.all | exact Visible.mark
      have eq : {x : ℕ | (x, i) ∈ gate S (cycle a b c) ⁻¹' U} =
          (S ∩ {x : ℕ | (x, cycle a b c i) ∈ U}) ∪ (Sᶜ ∩ {x : ℕ | (x, i) ∈ U}) := by
        ext x
        by_cases hx : x ∈ S <;> simp [Set.mem_preimage, gate_apply, hx]
      change Visible {x : ℕ | (x, i) ∈ gate S (cycle a b c) ⁻¹' U}
      rw [eq]
      exact (hs.inter (hu _)).union (hs.compl.inter (hu _))
  induction g using letters generalizing V with
  | one => exact hV
  | step a g ha ih => exact ih _ (letter a.val ha V hV)

private theorem moved (g : rayGroup) (h : g ≠ 1) (A : Finset Point) :
    ∃ p ∉ A, g.val p ≠ p := by
  obtain ⟨p, hp⟩ : ∃ p, g.val p ≠ p := by
    by_contra! e
    exact h (Subtype.ext (Perm.ext e))
  obtain ⟨S, hs, m, u⟩ : ∃ S : Set ℕ, Visible S ∧ p.1 ∈ S ∧
      ¬ ((g.val p).1 ∈ S ∧ (g.val p).2 = p.2) := by
    by_cases e : p.1 = (g.val p).1
    · exact ⟨Set.univ, Visible.all, Set.mem_univ _, fun t => hp (Prod.ext e.symm t.2)⟩
    obtain ⟨S, hs, m, ne⟩ := visible_pair e
    exact ⟨S, hs, m, fun t => ne t.1⟩
  let V := {q : Point | q.1 ∈ S ∧ q.2 = p.2}
  have hv : Sections V := by
    intro i
    by_cases hi : i = p.2
    · simpa [V, hi] using hs
    · simpa [V, hi] using Visible.all.compl
  have f := hs.inter (sections g V hv p.2).compl
  obtain ⟨r, hr⟩ := f.gaps ⟨p.1, m, u⟩
  obtain ⟨x, ⟨hx, ne⟩, lb, _⟩ := hr (A.sup Prod.fst + 1)
  refine ⟨(x, p.2), fun a => ?_, fun e => ne ?_⟩
  · have := Finset.le_sup (f := Prod.fst) a
    exact (Nat.not_succ_le_self _ (lb.trans this))
  · change g.val (x, p.2) ∈ V
    rw [e]
    exact ⟨hx, rfl⟩

private theorem avoid (g : rayGroup) (h : g ≠ 1) (n : ℕ) :
    ∃ A : Finset Point, A.card = n ∧ ∀ x ∈ A, g.val x ∉ A := by
  induction n with
  | zero => exact ⟨∅, by simp⟩
  | succ n ih =>
    obtain ⟨A, c, e⟩ := ih
    obtain ⟨p, hp, m⟩ := moved g h (A ∪ A.image g.val ∪ A.image g.val.symm)
    simp only [mem_union, not_or] at hp
    refine ⟨insert p A, by rw [card_insert_of_notMem hp.1.1, c], ?_⟩
    intro x hx
    rw [mem_insert] at hx ⊢
    rcases hx with rfl | hx
    · exact not_or.mpr ⟨m, fun a => hp.2 (mem_image.mpr ⟨_, a, g.val.symm_apply_apply x⟩)⟩
    · exact not_or.mpr ⟨fun a => hp.1.2 (mem_image.mpr ⟨x, hx, a⟩), e _ hx⟩

private theorem pack (A : Finset Point) (hA : A.card = 5) :
    ∃ f : rayGroup, ∀ i : Fin 5, f.val⁻¹ (0, i) ∈ A := by
  let F : Finset Point := univ.image (Prod.mk 0)
  have hF (p : Point) : p ∈ F ↔ p.1 = 0 := by
    obtain ⟨x, i⟩ := p
    simp [F, eq_comm]
  have cF : F.card = 5 := by
    rw [show F = _ from rfl, card_image_of_injective _ (by intro i j e; exact (Prod.mk.inj e).2)]
    simp
  let score (B : Finset Point) := F \ B
  suffices ∀ n, ∀ B : Finset Point, B.card = 5 → (score B).card ≤ n →
      ∃ f : rayGroup, ∀ i : Fin 5, f.val⁻¹ (0, i) ∈ B from this _ A hA le_rfl
  intro n
  induction n with
  | zero =>
    intro B _ h
    refine ⟨1, fun i => ?_⟩
    exact sdiff_eq_empty_iff_subset.mp (card_eq_zero.mp (by omega : (score B).card = 0))
      ((hF (0, i)).mpr rfl)
  | succ n ih =>
    intro B cB h
    by_cases full : F ⊆ B
    · exact ⟨1, fun i => full ((hF (0, i)).mpr rfl)⟩
    obtain ⟨⟨z, j⟩, hz, hj⟩ := not_subset.mp full
    have ez : z = 0 := (hF _).mp hz
    subst z
    have out : ¬ B ⊆ F := fun e => full (eq_of_subset_of_card_le e (by omega)).ge
    obtain ⟨⟨x, i⟩, hx, ne⟩ := not_subset.mp out
    obtain ⟨S, hs, e, m⟩ := visible_pair (show x ≠ 0 from fun a => ne ((hF _).mpr a))
    obtain ⟨a, b, c, r⟩ := rotate i j
    obtain ⟨f, hf, fixed⟩ := slide x j
    let g : rayGroup := f * ⟨gate S (cycle a b c), hs.gate_mem _ _ _⟩
    have hit : g.val (x, i) = (0, j) := by simp [g, Perm.mul_apply, gate_apply, e, r, hf]
    have keep (l) (hl : l ≠ j) : g.val (0, l) = (0, l) := by
      simp [g, Perm.mul_apply, gate_apply, m, fixed l hl]
    let D := B.image g.val
    have lt : score D ⊂ score B := by
      constructor
      · rintro ⟨y, l⟩ hy
        obtain ⟨u, v⟩ := mem_sdiff.mp hy
        have ey : y = 0 := (hF _).mp u
        subst y
        exact mem_sdiff.mpr ⟨u, fun t => v (mem_image.mpr
          ⟨_, t, keep l (fun q => hj (q ▸ t))⟩)⟩
      · intro sub
        exact (mem_sdiff.mp (sub (mem_sdiff.mpr ⟨hz, hj⟩))).2 (mem_image.mpr ⟨_, hx, hit⟩)
    have hc : D.card = 5 := (card_image_of_injective B g.val.injective).trans cB
    obtain ⟨u, hu⟩ := ih D hc (by have := card_lt_card lt; omega)
    refine ⟨u * g, fun l => ?_⟩
    obtain ⟨y, hy, eq⟩ := mem_image.mp (hu l)
    rw [Subgroup.coe_mul, mul_inv_rev, Perm.mul_apply, ← eq]
    simpa using hy

private theorem shrink {F : Fin 5 → Set ℕ} (h : ∀ i, Visible (F i)) (e : ∀ i, 0 ∈ F i) :
    ∃ S : Set ℕ, Visible S ∧ 0 ∈ S ∧ ∀ i, S ⊆ F i := by
  have aux (A : Finset (Fin 5)) : ∃ S : Set ℕ, Visible S ∧ 0 ∈ S ∧ ∀ i ∈ A, S ⊆ F i := by
    induction A using Finset.induction_on with
    | empty => exact ⟨_, Visible.all, Set.mem_univ _, by simp⟩
    | @insert i A _ ih =>
      obtain ⟨S, hs, m, u⟩ := ih
      refine ⟨S ∩ F i, hs.inter (h i), ⟨m, e i⟩, fun j hj => ?_⟩
      rcases mem_insert.mp hj with rfl | hj
      · exact Set.inter_subset_right
      · exact Set.inter_subset_left.trans (u j hj)
  obtain ⟨S, hs, m, u⟩ := aux univ
  exact ⟨S, hs, m, fun i => u i (mem_univ _)⟩

private theorem displaced [N.Normal] (h : N ≠ ⊥) : ∃ (g : rayGroup) (S : Set ℕ),
    g ∈ N ∧ Visible S ∧ 0 ∈ S ∧ ∀ p : Point, p.1 ∈ S → (g.val p).1 ∉ S := by
  obtain ⟨g, hg, ne⟩ := N.bot_or_exists_ne_one.resolve_left h
  obtain ⟨A, ha, u⟩ := avoid g ne 5
  obtain ⟨f, hf⟩ := pack A ha
  let b := f * g * f⁻¹
  have hb : b ∈ N := Subgroup.Normal.conj_mem g hg f
  have off (i : Fin 5) : 0 ≠ (b.val (0, i)).1 := by
    intro e
    have hm := hf (b.val (0, i)).2
    rw [show (0, (b.val (0, i)).2) = b.val (0, i) from Prod.ext e rfl] at hm
    apply u _ (hf i)
    simpa [b, Perm.mul_apply] using hm
  choose F hF using fun i => visible_pair (off i)
  obtain ⟨T, ht, mt, sub⟩ := shrink (fun i => (hF i).1) (fun i => (hF i).2.1)
  let V := {p : Point | p.1 ∉ T}
  have hv : Sections V := fun _ => ht.compl
  obtain ⟨S, hs, ms, le⟩ := shrink (sections b V hv) (fun i h => (hF i).2.2 (sub i h))
  refine ⟨b, T ∩ S, hb, ht.inter hs, ⟨mt, ms⟩, ?_⟩
  rintro ⟨x, i⟩ hx e
  exact le i hx.2 e.1

section
variable {Q : Type} [Group Q] {φ : rayGroup →* Q}

private def Kills (φ : rayGroup →* Q) (S : Set ℕ) := ∀ a b c, ∃ g : rayGroup,
  g.val = gate S (cycle a b c) ∧ φ g = 1

private theorem kills_local {g : rayGroup} (hg : φ g = 1) (hs : Visible S)
    (h : ∀ p : Point, p.1 ∈ S → (g.val p).1 ∉ S) : Kills φ S := by
  intro a b c
  obtain ⟨i, j, k, l, u, v, e⟩ := gate_inter S S a b c
  dsimp only at e
  rw [Set.inter_self] at e
  let A : rayGroup := ⟨_, hs.gate_mem i j k⟩
  let B : rayGroup := ⟨_, hs.gate_mem l u v⟩
  have dis : Perm.Disjoint (g * A * g⁻¹).val B.val := by
    intro x
    by_cases hx : x.1 ∈ S
    · left
      have ne : (g.val.symm x).1 ∉ S := by
        intro m
        have := h _ m
        exact this (by simpa using hx)
      simp [A, Perm.mul_apply, gate_apply, ne]
    · right
      simp [B, gate_apply, hx]
  have comm : (g * A * g⁻¹) * B = B * (g * A * g⁻¹) := Subtype.ext dis.commute.eq
  have eq : φ A * φ B = φ B * φ A := by simpa [hg] using congrArg φ comm
  refine ⟨A * B * A⁻¹ * B⁻¹, e.symm, ?_⟩
  rw [map_mul, map_mul, map_mul, map_inv, map_inv, eq, mul_assoc (φ B) (φ A),
    mul_inv_cancel, mul_one, mul_inv_cancel]

private theorem Kills.inter (h : Kills φ S) (ht : Visible T) : Kills φ (S ∩ T) := by
  intro a b c
  obtain ⟨i, j, k, l, u, v, e⟩ := gate_inter S T a b c
  obtain ⟨A, ha, hA⟩ := h i j k
  let B : rayGroup := ⟨_, ht.gate_mem l u v⟩
  refine ⟨A * B * A⁻¹ * B⁻¹, ?_, by simp [hA]⟩
  rw [Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv, ha]
  exact e.symm

private theorem Kills.pull (h : Kills φ S) (l : List (Fin 4)) : Kills φ (route l ⁻¹' S) := by
  induction l with
  | nil => exact h
  | cons j l ih =>
    intro a b c
    obtain ⟨g, hg, eq⟩ := ih a b c
    let f : rayGroup := ⟨_, horizontal_mem j⟩
    refine ⟨f⁻¹ * g * f, ?_, by simp [eq]⟩
    change _ = gate (move j ⁻¹' (route l ⁻¹' S)) _
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg, gate_preimage _ _ (move j)]
    rfl

private theorem Kills.union (h : Kills φ S) (g : Kills φ T) (ht : Visible T) :
    Kills φ (S ∪ T) := by
  intro a b c
  obtain ⟨x, hx, ex⟩ := h.inter ht.compl a b c
  obtain ⟨y, hy, ey⟩ := g a b c
  refine ⟨x * y, ?_, by simp [ex, ey]⟩
  rw [Subgroup.coe_mul, hx, hy]
  apply Perm.ext
  intro p
  by_cases e : p.1 ∈ T <;> by_cases d : p.1 ∈ S <;> simp [Perm.mul_apply, gate_apply, e, d]

private theorem Kills.all (h : Kills φ S) (hs : Visible S) (ne : S.Nonempty) :
    Kills φ Set.univ := by
  have aux (F : Finset (List (Fin 4))) : Kills φ (⋃ l ∈ F, route l ⁻¹' S) := by
    induction F using Finset.induction_on with
    | empty =>
      simp only [Finset.notMem_empty, Set.iUnion_of_empty, Set.iUnion_empty]
      intro a b c
      refine ⟨1, ?_, map_one _⟩
      apply Perm.ext
      intro p
      simp [gate_apply]
    | @insert l F _ ih =>
      rw [Finset.set_biUnion_insert, Set.union_comm]
      exact ih.union (h.pull l) (hs.word l)
  obtain ⟨F, cover⟩ := hs.cover ne
  have e : (⋃ l ∈ F, route l ⁻¹' S) = Set.univ := by
    apply Set.eq_univ_of_forall
    intro x
    obtain ⟨l, hl, m⟩ := cover x
    exact Set.mem_iUnion₂.mpr ⟨l, hl, m⟩
  rw [← e]
  exact aux F

private theorem same (h : Kills φ Set.univ) (j : Fin 4) (i l : Fin 5) :
    φ (hor j i) = φ (hor j l) := by
  obtain ⟨a, b, c, e⟩ := rotate i l
  obtain ⟨g, hg, u⟩ := h a b c
  have eq : g * hor j i = hor j l * g := by
    apply Subtype.ext
    rw [Subgroup.coe_mul, Subgroup.coe_mul, hg]
    apply Perm.ext
    rintro ⟨x, k⟩
    simp [hor, Perm.mul_apply, transport, gate_apply, ← e]
  simpa [u] using congrArg φ eq

private theorem small (h : Kills φ Set.univ) (surj : Function.Surjective φ) :
    ∃ f : (Bool × Bool × Bool × Bool) → Q, Function.Surjective f := by
  let X := fun j => φ (hor j 0)
  have comm (i j) : X i * X j = X j * X i := by
    have hd : Perm.Disjoint (hor i 0).val (hor j 1).val := by
      rintro ⟨x, a⟩
      by_cases e : a = 0
      · right
        simp [hor, transport, e]
      · left
        simp [hor, transport, e]
    have e : hor i 0 * hor j 1 = hor j 1 * hor i 0 := Subtype.ext hd.commute.eq
    have t := congrArg φ e
    rw [map_mul, map_mul, same h j 1 0] at t
    exact t
  have sq (j) : X j * X j = 1 := by
    have e : (hor j 0)⁻¹ = hor j 0 := Subtype.ext rfl
    change φ (hor j 0) * φ (hor j 0) = 1
    rw [← map_mul, inv_eq_iff_mul_eq_one.mp e, map_one]
  let bit (j : Fin 4) (a : Bool) := if a then X j else 1
  have flip (j a) : X j * bit j a = bit j (!a) := by cases a <;> simp [bit, sq]
  have thru (i j a y) : X i * (bit j a * y) = bit j a * (X i * y) := by
    cases a <;> simp [bit, ← mul_assoc, comm i j]
  let f := fun b : Bool × Bool × Bool × Bool =>
    bit 0 b.1 * (bit 1 b.2.1 * (bit 2 b.2.2.1 * bit 3 b.2.2.2))
  have gen (a : rayGroup) (ha : a.val ∈ alphabet) : φ a = 1 ∨ ∃ j, φ a = X j := by
    rcases ha with ⟨⟨j, i⟩, e⟩ | ⟨⟨d, i, j, k⟩, e⟩
    · have u : a = hor j i := Subtype.ext e.symm
      exact Or.inr ⟨j, u.symm ▸ same h j i 0⟩
    · have hs : Visible (if d then marked else Set.univ) := by
        cases d <;> first | exact Visible.mark | exact Visible.all
      obtain ⟨g, eg, x⟩ := h.inter hs i j k
      rw [Set.univ_inter] at eg
      exact Or.inl ((show g = a from Subtype.ext (eg.trans e)) ▸ x)
  refine ⟨f, fun x => ?_⟩
  obtain ⟨g, rfl⟩ := surj x
  induction g using letters with
  | one => exact ⟨(false, false, false, false), by simp [f, bit]⟩
  | step a g ha ih =>
    obtain ⟨⟨b, c, d, e⟩, eq⟩ := ih
    rw [map_mul, ← eq]
    rcases gen a ha with u | ⟨j, u⟩
    · rw [u, one_mul]
      exact ⟨_, rfl⟩
    rw [u]
    have cases' : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases cases' with rfl | rfl | rfl | rfl
    · exact ⟨(!b, c, d, e), by simp only [f]; rw [← mul_assoc (X 0), flip]⟩
    · exact ⟨(b, !c, d, e), by simp only [f]; rw [thru, ← mul_assoc (X 1), flip]⟩
    · exact ⟨(b, c, !d, e), by simp only [f]; rw [thru, thru, ← mul_assoc (X 2), flip]⟩
    · exact ⟨(b, c, d, !e), by simp only [f]; rw [thru, thru, thru, flip]⟩

end

/-- The unrestricted cycle of layers zero, one and two. -/
def witness : rayGroup := ⟨gate Set.univ (cycle 0 1 2), Visible.all.gate_mem 0 1 2⟩

/-- The unrestricted cycle is nonidentity, as seen on the bottom point of layer zero. -/
theorem witness_ne : witness ≠ 1 := by
  intro e
  have a : witness.val (0, 0) = (0, 1) := by
    have c : cycle 0 1 2 0 = 1 := by decide
    simp [witness, gate_apply, c]
  rw [e] at a
  exact (show (0 : Fin 5) ≠ 1 by decide) (congrArg Prod.snd a)

/-- Every nontrivial normal subgroup of the ray group contains the unrestricted cycle
of the first three layers and has finite index. -/
theorem normal [N.Normal] (h : N ≠ ⊥) : witness ∈ N ∧ N.FiniteIndex := by
  let φ := QuotientGroup.mk' N
  obtain ⟨g, S, hg, hs, e, H⟩ := displaced h
  have hg' : φ g = 1 := (QuotientGroup.eq_one_iff g).mpr hg
  have killed := (kills_local hg' hs H).all hs ⟨0, e⟩
  obtain ⟨a, ha, u⟩ := killed 0 1 2
  have ea : a = witness := Subtype.ext ha
  obtain ⟨f, hf⟩ := small killed (QuotientGroup.mk'_surjective N)
  exact ⟨ea ▸ (QuotientGroup.eq_one_iff a).mp u,
    Subgroup.finiteIndex_iff_finite_quotient.mpr (Finite.of_surjective f hf)⟩

end FragmentedRay
