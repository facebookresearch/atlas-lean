/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GroupTheory.CentralizerBlocks.Amalgam
public import MathlibExt.GroupTheory.CentralizerBlocks.Spelling
public import Mathlib.Algebra.Group.TypeTags.Basic
import Mathlib.Tactic

/-!
# Reading directions in an amalgam with a central cyclic factor

In the amalgam of a group with the direct product of a block and an infinite
cyclic group over that block, directions at the right vertex are indexed by
integers. The right stabilizer translates the indices. Their differences
therefore give invariant turn labels. The two turns flanking the
middle arc carry the same large label in the six-edge construction.
-/

namespace MathlibExt.GroupTheory.CentralizerBlocks.Directions

variable {G : Type} [Group G] (B : Subgroup G)

/-- The infinite cyclic group in additive coordinates. -/
public abbrev Cyclic := Multiplicative ℤ

/-- The two inclusions used to add an infinite cyclic direction to a subgroup. -/
public abbrev span := Amalgam.diagram B.subtype (MonoidHom.inl B Cyclic)

/-- The group in which the paths are drawn. -/
public abbrev Stage := Monoid.PushoutI (span B)

/-- The original group included on the left. -/
public abbrev incl : G →* Stage B := Monoid.PushoutI.of (φ := span B) false

/-- The extended subgroup included on the right. -/
public abbrev aux : (B × Cyclic) →* Stage B := Monoid.PushoutI.of (φ := span B) true

/-- The right vertex at the identity. -/
public abbrev w := CosetTree.root (span B) true

/-- The left vertex at the identity. -/
public abbrev u := CosetTree.root (span B) false

/-- The new central generator in the right factor. -/
@[expose] public def z : Stage B := aux B (1, Multiplicative.ofAdd 1)

/-- The two inclusions form an injective diagram by `Amalgam.injective`. -/
public theorem inj : ∀ i, Function.Injective (span B i) :=
  Amalgam.injective B.subtype_injective (fun _ _ e ↦ congrArg Prod.fst e)

/-- The left map is injective by `Monoid.PushoutI.of_injective`. -/
public theorem incl_inj : Function.Injective (incl B) :=
  Monoid.PushoutI.of_injective (inj B) false

/-- The right map is injective by `Monoid.PushoutI.of_injective`. -/
public theorem aux_inj : Function.Injective (aux B) :=
  Monoid.PushoutI.of_injective (inj B) true

/-- By `Amalgam.glue`, subgroup members have zero cyclic coordinate on the right. -/
public theorem glue (x : B) : incl B x = aux B (x, 1) :=
  Amalgam.glue B.subtype (MonoidHom.inl B Cyclic) x

/-- The left vertex is fixed by the left factor by `CosetTree.fixes_root`. -/
public theorem fix_u (x : G) : incl B x • u B = u B :=
  CosetTree.fixes_root.mpr ⟨x, rfl⟩

/-- The right vertex is fixed by the right factor by `CosetTree.fixes_root`. -/
public theorem fix_w (x : B × Cyclic) : aux B x • w B = w B :=
  CosetTree.fixes_root.mpr ⟨x, rfl⟩

/-- By `CosetTree.across_iff`, a left letter fixes the right vertex exactly when in the base. -/
public theorem across (x : G) : incl B x • w B = w B ↔ x ∈ B := by
  have he := CosetTree.across_iff (inj B) (i := false) (j := true) (by decide) (x := x)
  change incl B x • w B = w B ↔ x ∈ B.subtype.range at he
  rwa [Subgroup.range_subtype] at he

/-- By `CosetTree.across_iff`, a right letter fixes the left vertex precisely when
its cyclic coordinate vanishes. -/
public theorem across_aux (x : B × Cyclic) : aux B x • u B = u B ↔ x.2 = 1 := by
  rw [CosetTree.across_iff (inj B) (show true ≠ false by decide)]
  constructor
  · rintro ⟨b, rfl⟩
    rfl
  · exact fun h ↦ ⟨x.1, Prod.ext rfl h.symm⟩

local notation "H" => Stage B
local notation "V" => CosetTree.Vertex (span B)
local notation "T" => CosetTree.graph (span B)

/-- Direction at the right vertex selected by an integer power of the new generator. -/
@[expose] public def dir (j : ℤ) : V := z B ^ j • u B

private lemma power (j : ℤ) : z B ^ j = aux B (1, Multiplicative.ofAdd j) := by
  rw [z, ← map_zpow]
  congr 1
  exact Prod.ext (one_zpow j) (Multiplicative.toAdd.injective (by simp))

private lemma fix_power (j : ℤ) : z B ^ j • w B = w B := by
  rw [power, fix_w]

/-- Different integer powers give distinct directions at the right vertex. -/
public theorem dir_inj : Function.Injective (dir B) := by
  intro i j h
  have he : z B ^ (i - j) • u B = u B := by
    rw [sub_eq_neg_add, zpow_add, zpow_neg, mul_smul, inv_smul_eq_iff]
    exact h
  rw [power, across_aux] at he
  exact sub_eq_zero.mp (congrArg Multiplicative.toAdd he)

private lemma translate (x : B × Cyclic) (j : ℤ) :
    aux B x • dir B j = dir B (x.2.toAdd + j) := by
  have he : aux B x * z B ^ j = z B ^ (x.2.toAdd + j) * incl B x.1 := by
    rw [power, power, glue, ← map_mul, ← map_mul]
    congr 1
    ext <;> simp
  rw [dir, ← mul_smul, he, mul_smul, fix_u, dir]

private def turn (x y t : V) (k : ℤ) : Prop :=
  ∃ a : H, a • u B = x ∧ a • w B = y ∧ a • dir B k = t

private lemma shifted (g : H) (x y t : V) :
    turn B (g • x) (g • y) (g • t) = turn B x y t := by
  funext k
  apply propext
  constructor
  · rintro ⟨a, ha, hb, hc⟩
    exact ⟨g⁻¹ * a, by rw [mul_smul, ha, inv_smul_smul],
      by rw [mul_smul, hb, inv_smul_smul], by rw [mul_smul, hc, inv_smul_smul]⟩
  · rintro ⟨a, rfl, rfl, rfl⟩
    exact ⟨g * a, mul_smul _ _ _, mul_smul _ _ _, mul_smul _ _ _⟩

private noncomputable def label (x y t : V) : ℤ := Classical.epsilon (turn B x y t)

private lemma value (i j : ℤ) : label B (dir B i) (w B) (dir B j) = j - i := by
  have hex : ∃ k, turn B (dir B i) (w B) (dir B j) k := by
    refine ⟨j - i, z B ^ i, rfl, fix_power B i, ?_⟩
    rw [dir, ← mul_smul, ← zpow_add, add_sub_cancel, dir]
  obtain ⟨a, hx, hy, ht⟩ := Classical.epsilon_spec hex
  obtain ⟨x, rfl⟩ := CosetTree.fixes_root.mp hy
  change aux B x • u B = _ at hx
  change aux B x • dir B (label B (dir B i) (w B) (dir B j)) = _ at ht
  have h0 : dir B 0 = u B := by simp [dir]
  rw [← h0, translate, add_zero] at hx
  rw [translate, dir_inj B hx] at ht
  have := dir_inj B ht
  omega

/-- A choice of three separating letters for each code, with the first and
last equal. Neither type of letter may belong to the base. -/
public structure Letters where
  /-- The repeated outer letter. -/
  outer : ℤ → G
  /-- The middle letter. -/
  inner : ℤ → G
  /-- Every outer letter moves the right vertex. -/
  out : ∀ i, outer i ∉ B
  /-- Every middle letter moves the right vertex. -/
  inside : ∀ i, inner i ∉ B

/-- The word with two equal internal exponents and symmetric outer letters. -/
@[expose] public def mark {X : Type} [Group X] (c a y : X) (k : ℤ) : X :=
  c ^ k * a * c ^ (10 * k) * y * c ^ (10 * k) * a * c ^ k

variable {B} (F : Letters B)

/-- The marked word at a given code using the selected letters. -/
@[expose] public def marker (k : ℤ) : H :=
  mark (z B) (incl B (F.outer k)) (incl B (F.inner k)) k

private def step (a : H) (j : ℤ) (b : G) := a * z B ^ j * incl B b

private lemma step_u (a : H) (j : ℤ) (b : G) :
    step a j b • u B = a • dir B j := by
  rw [step, mul_smul, fix_u, mul_smul, dir]

private lemma step_w (a : H) (j : ℤ) {b : G} (hb : b ∉ B) :
    a • w B ≠ step a j b • w B := by
  intro h
  rw [step, mul_smul, mul_smul] at h
  have he := smul_left_cancel _ h
  exact hb ((across B _).mp (smul_left_cancel _ (by
    exact he.symm.trans (fix_power B j).symm)))

private lemma edge (a : H) : (T).Adj (a • w B) (a • u B) :=
  CosetTree.smul_adj _ (CosetTree.adjacent (by decide) 1)

private lemma step_edge (a : H) (j : ℤ) (b : G) :
    (T).Adj (a • w B) (step a j b • u B) := by
  have h := edge (a * z B ^ j)
  rw [mul_smul, fix_power, mul_smul] at h
  rw [step_u, dir]
  exact h

private lemma step_ne (a : H) {j : ℤ} (hj : j ≠ 0) (b : G) :
    a • u B ≠ step a j b • u B := by
  rw [step_u]
  apply (MulAction.injective a).ne
  have h := (dir_inj B).ne (Ne.symm hj)
  simpa [dir] using h

private lemma step_label (a : H) (j : ℤ) (b : G) :
    label B (a • u B) (a • w B) (step a j b • u B) = j := by
  rw [step_u, label, shifted]
  have he := value B 0 j
  simpa [dir, label] using he

private def path (k : ℤ) (i : ℤ) : V :=
  let a := step (1 : H) k (F.outer k)
  let b := step a (10 * k) (F.inner k)
  let c := step b (10 * k) (F.outer k)
  if i = 0 then w B else if i = 1 then a • u B else if i = 2 then a • w B
  else if i = 3 then b • u B else if i = 4 then b • w B
  else if i = 5 then c • u B else c • w B

private lemma path_adj (k i : ℤ) (hi : 0 ≤ i) (hi' : i < 6) :
    (T).Adj (path F k i) (path F k (i + 1)) := by
  interval_cases i
  · simpa only [one_smul] using! step_edge (1 : H) k (F.outer k)
  · exact (edge _).symm
  · exact step_edge _ _ _
  · exact (edge _).symm
  · exact step_edge _ _ _
  · exact (edge _).symm

private lemma path_straight (k : ℤ) (hk : k ≠ 0) (i : ℤ) (hi : 0 < i) (hi' : i < 6) :
    path F k (i - 1) ≠ path F k (i + 1) := by
  have hn : 10 * k ≠ 0 := by omega
  interval_cases i
  · simpa only [one_smul] using! step_w (1 : H) k (F.out k)
  · exact step_ne _ hn _
  · exact step_w _ _ (F.inside k)
  · exact step_ne _ hn _
  · exact step_w _ _ (F.out k)

private lemma free (hB : Block B) (k : ℤ) (hk : k ≠ 0)
    (a b : H) (he : a • Trace.arc (path F k) 3 = b • Trace.arc (path F k) 3) : a = b := by
  have he' : (b⁻¹ * a) • Trace.arc (path F k) 3 = Trace.arc (path F k) 3 := by
    rw [mul_smul, he, inv_smul_smul]
  apply (inv_mul_eq_one.mp _).symm
  have hm : Malnormal ((span B) (path F k 3).side).range := by
    change Malnormal B.subtype.range
    rw [Subgroup.range_subtype]
    exact hB.mal
  exact CosetTree.free_turn (inj B) hm (path_adj F k 2 (by decide) (by decide)).symm
    (path_adj F k 3 (by decide) (by decide)) (path_straight F k hk 3 (by decide) (by decide))
    (congrArg Prod.fst he') (congrArg (fun t ↦ t.2.1) he') (congrArg (fun t ↦ t.2.2) he')

/-- Given separating letters and a base block, the action on the amalgam tree
has invariant turn labels and free ordered middle arcs for all nonzero codes. -/
public noncomputable def geometry (hB : Block B) : Trace.Geometry H V where
  tree := T
  acyclic := CosetTree.isTree (inj B)
  move := CosetTree.smul_adj
  dist a := (CosetTree.translation a).dist_eq
  root := w B
  dir := dir B
  side := CosetTree.Vertex.side
  side_move := CosetTree.side_smul
  label := label B
  shift a x y t := congrArg Classical.epsilon (shifted B a x y t)
  value := value B
  mid k := Trace.arc (path F k) 3
  free := free F hB

/-- For a block base and separating letters, a marker with nonzero code of
absolute value at most two gives an active segment with that code at both
ends for any subgroup, by `Trace.Segment.six`. -/
public theorem active (hB : Block B) (J : Subgroup H) (k : ℤ) (hk : k ≠ 0)
    (h : -2 ≤ k ∧ k ≤ 2) :
    ∃ s : Trace.Segment (geometry F hB) J (marker F k) k k, s.Active := by
  let a := step (1 : H) k (F.outer k)
  let b := step a (10 * k) (F.inner k)
  let c := step b (10 * k) (F.outer k)
  have hm : marker F k = c * z B ^ k := by simp [c, b, a, marker, mark, step]
  apply Trace.Segment.six _ _ _ (path F k) k h rfl _ _ _ rfl rfl (path_adj F k)
    (path_straight F k hk) _ rfl
  · change c • w B = marker F k • w B
    rw [hm, mul_smul, fix_power]
  · change a • u B = dir B k
    exact (step_u (1 : H) k (F.outer k)).trans (one_smul _ _)
  · change c • u B = marker F k • dir B (-k)
    rw [hm, dir, mul_smul, zpow_neg, smul_inv_smul]
  · exact ⟨hk, Bool.false_ne_true, step_label a _ _, step_label b _ _⟩

/-- For the tree action of a block extension with separating letters, an element
with a marked line cannot fix any vertex. -/
public theorem marked_moves (hB : Block B) {J : Subgroup H} {a : H}
    (h : Trace.Marked (geometry F hB) J a) (v : V) : a • v ≠ v := by
  obtain ⟨l, _⟩ := h
  exact l.no_fixed (geometry F hB).acyclic ((geometry F hB).dist a) v

/-- A subgroup fixing the left vertex or one of its neighbors, with every
nonidentity member moving the distinguished right vertex. -/
@[expose] public def Near (B : Subgroup G) (A : Subgroup (Stage B)) : Prop :=
  (∃ v, (v = u B ∨ (CosetTree.graph (span B)).Adj (u B) v) ∧ ∀ a ∈ A, a • v = v) ∧
    ∀ a ∈ A, a ≠ 1 → a • w B ≠ w B

/-- For a base block with separating letters, any nonidentity member of a
subgroup satisfying `Near` gives a zero-code segment for any subgroup `J`. -/
public theorem short (hB : Block B) {A : Subgroup H} (hA : Near B A)
    (J : Subgroup H) {a : H} (ha : a ∈ A) (hn : a ≠ 1) :
    Nonempty (Trace.Segment (geometry F hB) J a 0 0) := by
  obtain ⟨⟨v, hv, hf⟩, hm⟩ := hA
  have hw := hm a ha hn
  have he := hf a ha
  have h0 : (geometry F hB).dir 0 = u B := by
    change dir B 0 = u B
    simp [dir]
  have had : (T).Adj (w B) (u B) := CosetTree.adjacent (by decide) 1
  by_cases hu : a • u B = u B
  · let p (i : ℤ) := if i = 0 then w B else if i = 1 then u B else a • w B
    have had' := edge a
    rw [hu] at had'
    refine ⟨Trace.Segment.short _ _ _ p 2 (Or.inl rfl) rfl rfl h0.symm ?_ rfl ?_ ?_⟩
    · rw [h0, hu]; rfl
    · intro i hi hi'
      interval_cases i
      · exact had
      · exact had'.symm
    · intro i hi hi'
      interval_cases i
      exact hw.symm
  · have h : (T).Adj (u B) v := hv.resolve_left (fun e ↦ hu (e ▸ he))
    have hside : v.side = true := Bool.eq_true_of_not_eq_false fun e ↦ h.1 e.symm
    have hne : w B ≠ v := fun e ↦ hw (by rw [e, he])
    have had' := CosetTree.smul_adj a h
    rw [he] at had'
    let p (i : ℤ) := if i = 0 then w B else if i = 1 then u B else if i = 2 then v
      else if i = 3 then a • u B else a • w B
    refine ⟨Trace.Segment.short _ _ _ p 4 (Or.inr rfl) rfl rfl h0.symm ?_ hside ?_ ?_⟩
    · rw [h0]; rfl
    · intro i hi hi'
      interval_cases i
      · exact had
      · exact h
      · exact had'.symm
      · exact (edge a).symm
    · intro i hi hi'
      interval_cases i
      · exact hne
      · exact Ne.symm hu
      · exact fun e ↦ hne (smul_left_cancel a (e.symm.trans he.symm))

end MathlibExt.GroupTheory.CentralizerBlocks.Directions
