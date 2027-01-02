/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumSubforestDefs
public import CSLibExt.Computability.CookLevin
import CSLibExt.Complexity.NPComplete.UndirectedPathGraphHamiltonianCircuitMemNP
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.Basic
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.Karp.CliqueComplete
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import Mathlib.Combinatorics.SimpleGraph.VertexCover
import Mathlib.Order.Interval.Finset.Nat

/-!
# From vertex cover to maximum subforest

Each vertex gets a branch of a tree. Two adjacent centers with complementary numbers of
leaves distinguish the branches even under non-induced copies. For each graph edge forbid
the tree consisting of its two branches. Deleting an attachment edge disables a branch,
and every deleted edge belongs to just one branch.

The reduction is derived here. For the hardness result see R. Shamir and D. Tsur,
*The maximum subforest problem: approximation and exact algorithms*, SODA 1998, Section 1.1
(not read; unverified). Membership in NP is proved in `MaximumSubforestMemNP`.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumSubforest

open Cslib.Complexity Cslib.Complexity.Karp
open InducedSubgraphWithPropertyPi (SimpleEdgeList)

private abbrev Edges := List (ℕ × ℕ)

/-! ### Numbered branches -/

-- Block i has offsets 0 (root), 1 (tip) and 2 through n+2 (leaves).
private def pos (n i r : ℕ) := i * (n + 3) + 1 + r

private def parent (n i a r : ℕ) :=
  if r = 0 then 0 else if r < a + 3 then pos n i 0 else pos n i 1

private def branch (n i a : ℕ) : Edges :=
  (List.range (n + 3)).map fun r => (parent n i a r, pos n i r)

private def layout (n m : ℕ) (label : ℕ → ℕ) : Edges :=
  (List.range m).flatMap fun i => branch n i (label i)

-- The extra block keeps the threshold positive even for the graph on no vertices.
private def host (n : ℕ) := layout n (n + 1) id

private def pattern (n u v : ℕ) := layout n 2 fun i => if i = 0 then u else v

variable {n m i j a b r s : ℕ} {label : ℕ → ℕ} {E : Edges}

private lemma block_index (hr : r < n + 3) : (pos n i r - 1) / (n + 3) = i := by
  apply Nat.div_eq_of_lt_le <;> simp only [pos, Nat.succ_mul] <;> omega

private lemma pos_eq (hr : r < n + 3) (hs : s < n + 3) (h : pos n i r = pos n j s) :
    i = j ∧ r = s := by
  have hij : i = j := by rw [← block_index (i := i) hr, h, block_index hs]
  subst j
  exact ⟨rfl, Nat.add_left_cancel h⟩

private lemma parent_lt (n i a r : ℕ) : parent n i a r < pos n i r := by
  unfold parent
  split_ifs <;> unfold pos <;> omega

private lemma mem_branch {e : ℕ × ℕ} :
    e ∈ branch n i a ↔ ∃ r < n + 3, (parent n i a r, pos n i r) = e := by
  simp only [branch, List.mem_map, List.mem_range]

private lemma mem_layout {e : ℕ × ℕ} :
    e ∈ layout n m label ↔ ∃ i < m, e ∈ branch n i (label i) := by
  simp only [layout, List.mem_flatMap, List.mem_range]

private lemma mem_host {x y : ℕ} :
    (x, y) ∈ host n ↔ ∃ i ≤ n, ∃ r < n + 3, parent n i i r = x ∧ pos n i r = y := by
  simp only [host, mem_layout, Nat.lt_succ_iff, mem_branch, Prod.mk.injEq, id_eq]

private lemma host_increasing (h : (a, b) ∈ host n) : a < b := by
  obtain ⟨i, -, r, -, rfl, rfl⟩ := mem_host.mp h
  exact parent_lt ..

private lemma unique_parent {x y z : ℕ} (hx : (x, z) ∈ layout n m label)
    (hy : (y, z) ∈ layout n m label) : x = y := by
  simp only [mem_layout, mem_branch, Prod.mk.injEq] at hx hy
  obtain ⟨i, -, r, hr, rfl, he⟩ := hx
  obtain ⟨j, -, s, hs, rfl, he'⟩ := hy
  obtain ⟨rfl, rfl⟩ := pos_eq hr hs (he.trans he'.symm)
  rfl

-- A non-backtracking path going away from the hub must continue outwards.
private lemma outward {x y z : ℕ} (h : (x, y) ∈ host n) (hne : x ≠ z)
    (hyz : (y, z) ∈ host n ∨ (z, y) ∈ host n) : (y, z) ∈ host n :=
  hyz.resolve_right fun hzy => hne (unique_parent h hzy)

private lemma internal_child {x y z : ℕ} (h : (x, y) ∈ host n) (h' : (y, z) ∈ host n) :
    ∃ i ≤ n, (x = 0 ∧ y = pos n i 0) ∨ (x = pos n i 0 ∧ y = pos n i 1) := by
  obtain ⟨i, hi, r, hr, rfl, rfl⟩ := mem_host.mp h
  obtain ⟨j, -, s, -, he, -⟩ := mem_host.mp h'
  refine ⟨i, hi, ?_⟩
  unfold parent at he
  split_ifs at he
  · unfold pos at he
    omega
  · obtain ⟨-, rfl⟩ := pos_eq hr (by omega) he.symm
    exact Or.inl ⟨rfl, rfl⟩
  · obtain ⟨-, rfl⟩ := pos_eq hr (by omega) he.symm
    exact Or.inr ⟨by simp [parent], rfl⟩

private lemma three_steps {x y z w : ℕ} (h : (x, y) ∈ host n) (h' : (y, z) ∈ host n)
    (h'' : (z, w) ∈ host n) : x = 0 ∧ ∃ i ≤ n, y = pos n i 0 ∧ z = pos n i 1 := by
  have hxy := host_increasing h
  obtain ⟨i, hi, he | he⟩ := internal_child h' h''
  · omega
  have he0 : (0, pos n i 0) ∈ host n := (mem_host.mpr ⟨i, hi, 0, by omega, rfl, rfl⟩)
  rw [he.1] at h
  exact ⟨unique_parent h he0, i, hi, he⟩

-- The children of the two centers occupy consecutive intervals of complementary lengths.
private lemma root_child {y : ℕ} (h : (pos n j 0, y) ∈ host n) :
    y ∈ Finset.Ico (pos n j 1) (pos n j (j + 3)) := by
  obtain ⟨i, -, r, hr, he, rfl⟩ := mem_host.mp h
  unfold parent at he
  split_ifs at he
  · unfold pos at he
    omega
  · obtain ⟨rfl, -⟩ := pos_eq (by omega) (by omega) he
    rw [Finset.mem_Ico]
    unfold pos
    omega
  · have := (pos_eq (by omega) (by omega) he).2
    contradiction

private lemma tip_child {y : ℕ} (h : (pos n j 1, y) ∈ host n) :
    y ∈ Finset.Ico (pos n j (j + 3)) (pos n j (n + 3)) := by
  obtain ⟨i, -, r, hr, he, rfl⟩ := mem_host.mp h
  unfold parent at he
  split_ifs at he
  · unfold pos at he
    omega
  · have := (pos_eq (by omega) (by omega) he).2
    contradiction
  · obtain ⟨rfl, -⟩ := pos_eq (by omega) (by omega) he
    rw [Finset.mem_Ico]
    unfold pos
    omega

private def Sends (f : ℕ → ℕ) (D E : Edges) : Prop :=
  ∀ ⦃x y : ℕ⦄, (x, y) ∈ D → (f x, f y) ∈ E ∨ (f y, f x) ∈ E

variable {f : ℕ → ℕ}

private lemma branch_edge (hf : Sends f (branch n i a) E) (hr : r < n + 3) :
    (f (parent n i a r), f (pos n i r)) ∈ E ∨ (f (pos n i r), f (parent n i a r)) ∈ E :=
  hf (mem_branch.mpr ⟨r, hr, rfl⟩)

private lemma image_centers (ha : a < n) (inj : Function.Injective f)
    (hf : Sends f (branch n i a) (host n)) (h : (f 0, f (pos n i 0)) ∈ host n) :
    f 0 = 0 ∧ ∃ j ≤ n, f (pos n i 0) = pos n j 0 ∧ f (pos n i 1) = pos n j 1 := by
  have ht := branch_edge (r := 1) hf (by omega)
  have hw := branch_edge (r := a + 3) hf (by omega)
  simp only [parent, show 1 ≠ (0 : ℕ) by decide, show 1 < a + 3 by omega,
    show a + 3 ≠ 0 by omega, lt_self_iff_false, ↓reduceIte] at ht hw
  have ht' := outward h (inj.ne (by unfold pos; omega)) ht
  exact three_steps h ht' (outward ht' (inj.ne (by unfold pos; omega)) hw)

private lemma image_label (ha : a < n) (inj : Function.Injective f)
    (hf : Sends f (branch n i a) (host n)) (h : (f 0, f (pos n i 0)) ∈ host n) :
    f (pos n i 0) = pos n a 0 := by
  obtain ⟨-, j, hj, hc, ht⟩ := image_centers ha inj hf h
  have hi : Function.Injective (fun r => f (pos n i r)) :=
    fun _ _ he => Nat.add_left_cancel (inj he)
  have left : (Finset.Ico 1 (a + 3)).card ≤ (Finset.Ico (pos n j 1) (pos n j (j + 3))).card := by
    refine Finset.card_le_card_of_injOn _ ?_ hi.injOn
    intro r hr
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hr
    have he := branch_edge (r := r) hf (by omega)
    rw [show parent n i a r = pos n i 0 by simp [parent, hu, show r ≠ 0 by omega]] at he
    have hy := outward h (inj.ne (by unfold pos; omega)) he
    rw [hc] at hy
    exact root_child hy
  have right : (Finset.Ico (a + 3) (n + 3)).card ≤
      (Finset.Ico (pos n j (j + 3)) (pos n j (n + 3))).card := by
    refine Finset.card_le_card_of_injOn _ ?_ hi.injOn
    intro r hr
    obtain ⟨hl, hu⟩ := Finset.mem_Ico.mp hr
    have he := branch_edge hf hu
    rw [show parent n i a r = pos n i 1 by simp [parent, not_lt.mpr hl, show r ≠ 0 by omega]] at he
    have he' := branch_edge (r := 1) hf (by omega)
    rw [show parent n i a 1 = pos n i 0 by simp [parent]] at he'
    have htip := outward h (inj.ne (by unfold pos; omega)) he'
    have hy := outward htip (inj.ne (by unfold pos; omega)) he
    rw [ht] at hy
    exact tip_child hy
  simp only [Nat.card_Ico, pos] at left right
  have : j = a := by omega
  exact this ▸ hc

private lemma pattern_mem {u v x y : ℕ} :
    (x, y) ∈ pattern n u v ↔ (x, y) ∈ branch n 0 u ∨ (x, y) ∈ branch n 1 v := by
  simp [pattern, layout, List.range_succ]

private lemma Sends.weaken {D D' E' : Edges} (hf : Sends f D E) (hd : D' ⊆ D) (he : E ⊆ E') :
    Sends f D' E' := fun _ _ h => (hf (hd h)).imp (@he _) (@he _)

-- A copy of the two-branch pattern uses the two specified attachments, even if
-- all we know about the copy is that it is injective and preserves edges.
private lemma rigidity {u v : ℕ} (hu : u < n) (hv : v < n) (hE : E ⊆ host n)
    (inj : Function.Injective f) (hf : Sends f (pattern n u v) E) :
    (0, pos n u 0) ∈ E ∧ (0, pos n v 0) ∈ E := by
  have hl : Sends f (branch n 0 u) E := fun _ _ h => hf (pattern_mem.mpr (.inl h))
  have hr : Sends f (branch n 1 v) E := fun _ _ h => hf (pattern_mem.mpr (.inr h))
  have h₀ := branch_edge (r := 0) hl (by omega)
  have h₁ := branch_edge (r := 0) hr (by omega)
  simp only [parent, ↓reduceIte] at h₀ h₁
  have hl' := hl.weaken (List.Subset.refl _) hE
  have hr' := hr.weaken (List.Subset.refl _) hE
  have hub : f 0 = 0 := by
    rcases h₀ with h | h
    · exact (image_centers hu inj hl' (hE h)).1
    rcases h₁ with h' | h'
    · exact (image_centers hv inj hr' (hE h')).1
    have := inj (unique_parent (hE h) (hE h'))
    simp [pos] at this
  have forward : ∀ {x}, (f 0, x) ∈ E ∨ (x, f 0) ∈ E → (f 0, x) ∈ E := by
    intro x he
    exact he.resolve_right fun h => (Nat.not_lt_zero x) (hub ▸ host_increasing (hE h))
  have h1 := forward h₀
  have h2 := forward h₁
  have l := image_label hu inj hl' (hE h1)
  have r := image_label hv inj hr' (hE h2)
  rw [hub, l] at h1
  rw [hub, r] at h2
  exact ⟨h1, h2⟩

/-! ### Intact branches and covers -/

private def owner (n : ℕ) (e : ℕ × ℕ) := (e.2 - 1) / (n + 3)

private lemma owner_eq {e : ℕ × ℕ} (h : e ∈ branch n i a) : owner n e = i := by
  obtain ⟨r, hr, rfl⟩ := mem_branch.mp h
  exact block_index hr

private lemma layout_length (n m : ℕ) (l : ℕ → ℕ) :
    (layout n m l).length = m * (n + 3) := by
  induction m with
  | zero => simp [layout]
  | succ m ih =>
    unfold layout at *
    rw [List.range_succ, List.flatMap_append, List.length_append, ih]
    simp [branch, Nat.succ_mul]

private lemma layout_nodup (n m : ℕ) (l : ℕ → ℕ) : (layout n m l).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact List.nodup_range.map fun _ _ he => Nat.add_left_cancel (congrArg Prod.snd he)
  · refine (List.nodup_range (n := m)).imp ?_
    intro i j h e h₁ h₂
    exact h ((owner_eq h₁).symm.trans (owner_eq h₂))

private def Intact (n : ℕ) (E : Edges) (i : ℕ) := branch n i i ⊆ E

private lemma cover_of_deletions {k : ℕ} (hk : k ≤ n) (hE : E.Sublist (host n))
    (hlen : (n + 1) * (n + 3) - k ≤ E.length) :
    ∃ C : Finset (Fin n), C.card = k ∧ ∀ i : Fin n, i ∉ C → Intact n E i.val := by
  let gone := (host n).toFinset \ E.toFinset
  have sub : E.toFinset ⊆ (host n).toFinset := by
    exact fun _ h => List.mem_toFinset.mpr (hE.subset (List.mem_toFinset.mp h))
  have hnod : (host n).Nodup := layout_nodup ..
  have hg : gone.card ≤ k := by
    unfold gone
    rw [Finset.card_sdiff_of_subset sub, List.toFinset_card_of_nodup hnod,
      List.toFinset_card_of_nodup (hE.nodup hnod), host, layout_length]
    omega
  let broken := Finset.univ.filter fun i : Fin n => i.val ∈ gone.image (owner n)
  have hb : broken.card ≤ k := by
    have h : broken.card ≤ (gone.image (owner n)).card :=
      Finset.card_le_card_of_injOn Fin.val (fun i hi => (Finset.mem_filter.mp hi).2)
        Fin.val_injective.injOn
    exact h.trans (Finset.card_image_le.trans hg)
  obtain ⟨C, hC, -, hcard⟩ := Finset.exists_subsuperset_card_eq
    (Finset.subset_univ broken) hb (by simpa using hk)
  refine ⟨C, hcard, ?_⟩
  intro i hi e he
  by_contra hn
  have hm : e ∈ host n := mem_layout.mpr ⟨i.val, by omega, he⟩
  have hmiss : e ∈ gone := Finset.mem_sdiff.mpr
    ⟨List.mem_toFinset.mpr hm, fun h => hn (List.mem_toFinset.mp h)⟩
  exact hi (hC (Finset.mem_filter.mpr ⟨Finset.mem_univ _,
    Finset.mem_image.mpr ⟨e, hmiss, owner_eq he⟩⟩))

/-! ### The numbered graphs are trees -/

private lemma pos_lt (hi : i < m) (hr : r < n + 3) : pos n i r < m * (n + 3) + 1 := by
  have h := Nat.mul_le_mul_right (n + 3) hi
  rw [Nat.succ_mul] at h
  unfold pos
  omega

private lemma layout_bounds (h : (a, b) ∈ layout n m label) :
    a < b ∧ b < m * (n + 3) + 1 := by
  obtain ⟨i, hi, he⟩ := mem_layout.mp h
  obtain ⟨r, hr, he⟩ := mem_branch.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
  exact ⟨parent_lt .., pos_lt hi hr⟩

private lemma layout_simple (n m : ℕ) (l : ℕ → ℕ) :
    SimpleEdgeList (m * (n + 3) + 1) (layout n m l) := by
  refine ⟨layout_nodup .., ?_⟩
  rintro ⟨a, b⟩ h
  obtain ⟨h₁, h₂⟩ := layout_bounds h
  exact ⟨h₁.trans h₂, h₂, h₁.ne, fun hr => h₁.asymm (layout_bounds hr).1⟩

private lemma layout_tree (n m : ℕ) (l : ℕ → ℕ) :
    (edgeGraph (m * (n + 3) + 1) (layout n m l)).IsTree := by
  let N := m * (n + 3) + 1
  let D := layout n m l
  have incoming (y : Fin N) (hy : y ≠ 0) : ∃ x : Fin N, (x.val, y.val) ∈ D := by
    have hy' : y.val ≠ 0 := fun he => hy (Fin.ext he)
    let i := (y.val - 1) / (n + 3)
    let r := (y.val - 1) % (n + 3)
    have hi : i < m := (Nat.div_lt_iff_lt_mul (by omega : 0 < n + 3)).mpr (by unfold N at *; omega)
    have hr : r < n + 3 := Nat.mod_lt _ (by omega)
    have eq : pos n i r = y.val := by
      have hd := Nat.div_add_mod (y.val - 1) (n + 3)
      rw [Nat.mul_comm (n + 3)] at hd
      unfold pos i r
      omega
    have h := (parent_lt n i (l i) r).trans (pos_lt hi hr)
    exact ⟨⟨_, h⟩, mem_layout.mpr ⟨i, hi, mem_branch.mpr ⟨r, hr, Prod.ext rfl eq⟩⟩⟩
  let par (y : Fin N) := if h : y ≠ 0 then (incoming y h).choose else y
  have hp (y : Fin N) (h : y ≠ 0) : ((par y).val, y.val) ∈ D := by
    simpa only [par, dite_eq_left h] using (incoming y h).choose_spec
  have iff (x y : Fin N) : (x.val, y.val) ∈ D ↔ y ≠ 0 ∧ par y = x := by
    constructor
    · intro h
      have hy : y ≠ 0 := by
        rintro rfl
        exact (Nat.not_lt_zero _) (layout_bounds h).1
      exact ⟨hy, Fin.ext (unique_parent (hp y hy) h)⟩
    · rintro ⟨hy, rfl⟩
      exact hp y hy
  have eq : edgeGraph N D = SimpleGraph.fromRel (fun x y : Fin N => x ≠ 0 ∧ par x = y) := by
    ext x y
    rw [edgeGraph, SimpleGraph.fromRel_adj, SimpleGraph.fromRel_adj, iff, iff, or_comm]
  rw [show edgeGraph (m * (n + 3) + 1) (layout n m l) = edgeGraph N D from rfl, eq]
  exact UndirectedPathGraphHamiltonianCircuit.isTree_of_parent 0 par Fin.val
    (fun y hy => (layout_bounds (hp y hy)).1)

/-! ### Passing between copies and injections of labels -/

private lemma sends_of_copy {D : Edges} (hd : SimpleEdgeList m D)
    (c : SimpleGraph.Copy (edgeGraph m D) (edgeGraph n E)) :
    ∃ f : ℕ → ℕ, Function.Injective f ∧ Sends f D E := by
  let g (x : ℕ) := if h : x < m then (c ⟨x, h⟩).val else n + x
  refine ⟨g, ?_, ?_⟩
  · intro x y he
    unfold g at he
    split_ifs at he with hx hy hy
    · exact congrArg Fin.val (c.injective (Fin.ext he))
    · omega
    · omega
    · omega
  · intro x y he
    obtain ⟨hx, hy, hne, -⟩ := hd.2 _ he
    have hxy : (edgeGraph m D).Adj ⟨x, hx⟩ ⟨y, hy⟩ :=
      (SimpleGraph.fromRel_adj _ _ _).mpr ⟨fun h => hne (congrArg Fin.val h), Or.inl he⟩
    have him := (SimpleGraph.fromRel_adj _ _ _).mp (c.toHom.map_adj hxy)
    simpa only [g, dite_eq_left hx, dite_eq_left hy, SimpleGraph.Copy.toHom_apply] using him.2

private lemma copy_of_sends {D : Edges} (inj : Function.Injective f)
    (hbound : ∀ x < m, f x < n) (hs : Sends f D E) :
    Nonempty (SimpleGraph.Copy (edgeGraph m D) (edgeGraph n E)) := by
  let g (x : Fin m) : Fin n := ⟨f x, hbound x x.isLt⟩
  have hg : Function.Injective g := fun _ _ he => Fin.ext (inj (congrArg Fin.val he))
  refine ⟨⟨⟨g, ?_⟩, hg⟩⟩
  intro x y he
  obtain ⟨hne, h⟩ := (SimpleGraph.fromRel_adj _ _ _).mp he
  refine (SimpleGraph.fromRel_adj _ _ _).mpr ⟨hg.ne hne, ?_⟩
  exact h.elim (fun hxy => hs hxy) (fun hyx => (hs hyx).symm)

-- Translate the two whole blocks into increasing, disjoint intervals of host labels.
private def place (n u v x : ℕ) :=
  if x = 0 then 0 else if x ≤ n + 3 then u * (n + 3) + x else v * (n + 3) + (x - (n + 3))

private lemma send_branch (h0 : f 0 = 0) (hpos : ∀ r < n + 3, f (pos n i r) = pos n a r)
    (ha : Intact n E a) : Sends f (branch n i a) E := by
  intro x y he
  obtain ⟨r, hr, h⟩ := mem_branch.mp he
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  left
  apply ha
  refine mem_branch.mpr ⟨r, hr, Prod.ext ?_ (hpos r hr).symm⟩
  change parent n a a r = f (parent n i a r)
  unfold parent
  split_ifs <;> simp [h0, hpos 0 (by omega), hpos 1 (by omega)]

private lemma intact_copy {u v : ℕ} (huv : u < v) (hv : v < n) (l : Intact n E u)
    (r : Intact n E v) : Nonempty (SimpleGraph.Copy
      (edgeGraph (2 * (n + 3) + 1) (pattern n u v)) (edgeGraph ((n + 1) * (n + 3) + 1) E)) := by
  have hgap := Nat.mul_le_mul_right (n + 3) huv
  rw [Nat.succ_mul] at hgap
  have htop := Nat.mul_le_mul_right (n + 3) hv
  rw [Nat.succ_mul] at htop
  have mono : StrictMono (place n u v) := by
    intro x y h
    unfold place
    split_ifs <;> omega
  apply copy_of_sends mono.injective
  · intro x hx
    rw [Nat.succ_mul]
    unfold place
    split_ifs <;> omega
  · have h0 : place n u v 0 = 0 := rfl
    have hl : Sends (place n u v) (branch n 0 u) E := by
      refine send_branch h0 ?_ l
      intro a ha
      simp only [place, pos, Nat.zero_mul]
      split_ifs <;> omega
    have hr : Sends (place n u v) (branch n 1 v) E := by
      refine send_branch h0 ?_ r
      intro a ha
      simp only [place, pos, Nat.one_mul]
      split_ifs <;> omega
    intro x y he
    exact (pattern_mem.mp he).elim (fun h => hl h) (fun h => hr h)

/-! ### Vertex covers and forbidden subtrees -/

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
  (cliqueToDensest edgesOfBits edge_increasing mem_edges)

private def forbidden (n : ℕ) (e : ℕ × ℕ) :=
  (2 * (n + 3) + 1, pattern n e.1 e.2)

private def instanceOf (n : ℕ) (es : Edges) (k : ℕ) : MaximumSubforestInstance :=
  ((n + 1) * (n + 3) + 1, host n, es.map (forbidden n),
    if n < k then 0 else (n + 1) * (n + 3) - k)

private lemma well_formed {k : ℕ} {es : Edges} : WellFormed (instanceOf n es k) ↔ k ≤ n := by
  have hpos : n < (n + 1) * (n + 3) := by rw [Nat.succ_mul]; omega
  constructor
  · intro h
    have := h.2.2.2
    simp only [instanceOf] at this
    split_ifs at this <;> omega
  · intro hk
    refine ⟨layout_simple .., layout_tree .., ?_, ?_⟩
    · intro T ht
      obtain ⟨e, -, rfl⟩ := List.mem_map.mp ht
      exact ⟨layout_simple n 2 (fun i => if i = 0 then e.1 else e.2),
        layout_tree n 2 (fun i => if i = 0 then e.1 else e.2)⟩
    · simp only [instanceOf, ite_eq_right (not_lt.mpr hk)]
      omega

variable {bits : List Bool} {k : ℕ}

private lemma cover_of_feasible (hb : bits.length = (pairs n).length) (hk : k ≤ n)
    (h : MaximumSubforestFeasible (instanceOf n (edgesOfBits n bits) k)) :
    ∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bits).IsVertexCover (C : Set (Fin n)) := by
  obtain ⟨E, hsub, hlen, hfree⟩ := h
  simp only [instanceOf, ite_eq_right (not_lt.mpr hk)] at hlen
  obtain ⟨C, hc, intact⟩ := cover_of_deletions hk hsub hlen
  have hit (u v : Fin n) (huv : u.val < v.val) (hbit : adjBits n bits u v = true) :
      u ∈ C ∨ v ∈ C := by
    by_contra! hmiss
    have he := (mem_edges hb huv v.isLt).mpr hbit
    have hT : forbidden n (u, v) ∈ (edgesOfBits n bits).map (forbidden n) :=
      List.mem_map_of_mem he
    exact hfree _ hT (intact_copy huv v.isLt (intact u hmiss.1) (intact v hmiss.2))
  refine ⟨C, hc, ?_⟩
  intro u v h
  obtain ⟨hne, hbit⟩ := h
  rcases lt_or_gt_of_ne (show u.val ≠ v.val from fun he => hne (Fin.ext he)) with hlt | hlt
  · exact hit u v hlt hbit
  · exact (hit v u hlt (by rwa [adjBits_comm])).symm

private lemma feasible_of_cover (hb : bits.length = (pairs n).length) (C : Finset (Fin n))
    (hc : C.card = k) (hcov : (toGraph n bits).IsVertexCover (C : Set (Fin n))) :
    MaximumSubforestFeasible (instanceOf n (edgesOfBits n bits) k) := by
  let cut := C.image fun i => (0, pos n i.val 0)
  let E := (host n).filter fun e => decide (e ∉ cut)
  have hsub : E.Sublist (host n) := List.filter_sublist
  have kept : E.toFinset = (host n).toFinset \ cut := by
    ext e
    simp [E]
  refine ⟨E, hsub, ?_, ?_⟩
  · have hnod : (host n).Nodup := layout_nodup ..
    have hlen := Finset.le_card_sdiff cut (host n).toFinset
    rw [← kept, List.toFinset_card_of_nodup (hsub.nodup hnod),
      List.toFinset_card_of_nodup hnod, host, layout_length] at hlen
    have hcut : cut.card ≤ k := Finset.card_image_le.trans hc.le
    simp only [instanceOf]
    split_ifs <;> omega
  · intro T hT
    obtain ⟨⟨u, v⟩, he, rfl⟩ := List.mem_map.mp hT
    have huv : u < v := (edge_increasing he).1
    have hv : v < n := (edge_increasing he).2
    have hadj : (toGraph n bits).Adj ⟨u, huv.trans hv⟩ ⟨v, hv⟩ :=
      ⟨fun h => huv.ne (congrArg Fin.val h), (mem_edges hb huv hv).mp he⟩
    rintro ⟨c⟩
    obtain ⟨f, inj, hf⟩ := sends_of_copy
      (layout_simple n 2 (fun i => if i = 0 then u else v)) c
    obtain ⟨hl, hr⟩ := rigidity (huv.trans hv) hv hsub.subset inj hf
    have absent (i : Fin n) (hi : i ∈ C) : (0, pos n i.val 0) ∉ E := by
      intro h
      exact (of_decide_eq_true (List.mem_filter.mp h).2) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    exact (hcov hadj).elim (fun hi => absent _ hi hl) (fun hi => absent _ hi hr)

private lemma correct_instance (hb : bits.length = (pairs n).length) :
    (WellFormed (instanceOf n (edgesOfBits n bits) k) ∧
      MaximumSubforestFeasible (instanceOf n (edgesOfBits n bits) k)) ↔
    ∃ C : Finset (Fin n), C.card = k ∧ (toGraph n bits).IsVertexCover (C : Set (Fin n)) := by
  rw [well_formed]
  constructor
  · exact fun h => cover_of_feasible hb h.1 h.2
  · rintro ⟨C, hc, hcov⟩
    exact ⟨by simpa [hc] using C.card_le_univ, feasible_of_cover hb C hc hcov⟩

/-! ### Polynomial time on all bit strings -/

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyPack polyIte polyIsEmpty)
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyEncode polyConst)

section Encoding

variable {α : Type} [BitstringEncoding α]

private lemma poly_branch {N I A : α → ℕ} (hn : PolyRaw N) (hi : PolyRaw I) (ha : PolyRaw A)
    (hw : PolyRaw fun x => List.range (N x + 3)) :
    PolyRaw (fun x => branch (N x) (I x) (A x)) := by
  refine PolyRaw.listMap (f := fun x r =>
    (parent (N x) (I x) (A x) r, pos (N x) (I x) r)) hw ?_
  unfold parent pos
  fun_prop

private lemma poly_layout {N M : α → ℕ} {L : α → ℕ → ℕ} (hn : PolyRaw N)
    (hw : PolyRaw fun x => List.range (N x + 3)) (hm : PolyRaw fun x => List.range (M x))
    (hl : PolyRaw fun p : α × ℕ => L p.1 p.2) :
    PolyRaw (fun x => layout (N x) (M x) (L x)) := by
  refine PolyRaw.listFlatMap (f := fun x i => branch (N x) i (L x i)) hm ?_
  exact poly_branch (PolyRaw.fst.comp hn) PolyRaw.snd hl (PolyRaw.fst.comp hw)

private lemma poly_forbidden {N : α → ℕ} (hn : PolyRaw N)
    (hw : PolyRaw fun x => List.range (N x + 3)) :
    PolyRaw (fun p : α × (ℕ × ℕ) => forbidden (N p.1) p.2) := by
  unfold forbidden pattern
  refine PolyRaw.pair (by fun_prop) ?_
  exact poly_layout (M := fun _ => 2)
    (L := fun p : α × (ℕ × ℕ) => fun i => if i = 0 then p.2.1 else p.2.2)
    (PolyRaw.fst.comp hn) (PolyRaw.fst.comp hw) (PolyRaw.const _) (by fun_prop)

end Encoding

-- The second component is the output of cliqueToDensest before encoding. Carrying
-- the original word bounds the binary vertex count even on arbitrary input tuples.
private abbrev Input := List Bool × ℕ × Edges × ℕ × ℕ

private def size (p : Input) : ℕ := if p.1.length < p.2.1 then p.1.length else p.2.1

private def build (p : Input) : MaximumSubforestInstance :=
  instanceOf (size p) p.2.2.1 p.2.2.2.1

private lemma poly_build : PolyRaw build := by
  have hn : PolyRaw size := by unfold size; fun_prop
  have hsize (p : Input) : size p ≤ (bitEncode p).length := by
    have hl := (PolyRaw.length_le_encode_list p.1).trans (PolyRaw.length_encode_fst_le p)
    unfold size
    split <;> omega
  have hr (b : ℕ) : PolyRaw (fun p : Input => List.range (size p + b)) := by
    refine PolyRaw.range (hn.natAdd (PolyRaw.const b)) (Polynomial.X + Polynomial.C b) ?_
    intro p
    simpa using Nat.add_le_add_right (hsize p) b
  have hhost : PolyRaw (fun p => host (size p)) :=
    poly_layout (M := fun p => size p + 1) (L := fun _ => id) hn (hr 3) (hr 1) PolyRaw.snd
  have hlist : PolyRaw (fun p : Input => p.2.2.1.map (forbidden (size p))) :=
    PolyRaw.listMap (f := fun p => forbidden (size p)) (by fun_prop) (poly_forbidden hn (hr 3))
  unfold build instanceOf
  exact PolyRaw.pair (by fun_prop) (hhost.pair (hlist.pair (by fun_prop)))

private def reduce (F : List Bool → List Bool) (x : List Bool) : List Bool :=
  if (cliqueToDensest x).isEmpty then []
  else F (delimit (bitEncode x) ++ cliqueToDensest x)

private lemma poly_reduce {F : List Bool → List Bool} (hF : IsPolyTime F) :
    IsPolyTime (reduce F) :=
  polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
    ((polyPack (polyEncode (α := List Bool)) isPolyTime_cliqueToDensest).comp hF)

private lemma reduce_correct {F : List Bool → List Bool}
    (hf : ∀ p : Input, F (bitEncode p) = bitEncode (build p)) (x : List Bool) :
    vertexCoverDec x = maximumSubforestDec (reduce F x) := by
  have reject (h : cliqueToDensest x = []) : maximumSubforestDec (reduce F x) = false := by
    rw [show reduce F x = [] by simp [reduce, h]]
    rfl
  rcases hx : decodeKG x with _ | ⟨k, n, w⟩
  · rw [reject (by simp [cliqueToDensest, hx])]
    exact kgDec_of_decodeKG_eq_none hx
  obtain rfl := decodeKG_eq_some_iff.mp hx
  by_cases hb : w.length = (pairs n).length
  · let d := (n, edgesOfBits n w, k, k.choose 2)
    have hd : cliqueToDensest (encodeKG k n w) = bitEncode d := by
      simp [cliqueToDensest, hb, d]
    have hne : (bitEncode d).isEmpty = false := by
      rw [PolyRaw.encode_prod]
      cases bitEncode d.1 <;> rfl
    have hn : size (encodeKG k n w, d) = n := by
      simp only [size, d, encodeKG, List.length_append, List.length_replicate, List.length_cons]
      split <;> omega
    have he : reduce F (encodeKG k n w) = bitEncode (instanceOf n (edgesOfBits n w) k) := by
      simp only [reduce, hd, hne, Bool.false_eq_true, ↓reduceIte]
      rw [← PolyRaw.encode_pair, hf, build, hn]
    apply Bool.eq_iff_iff.mpr
    rw [vertexCoverDec, kgDec_encodeKG_eq_true, and_iff_right hb, he]
    simp only [maximumSubforestDec, bitDecode_bitEncode, decide_eq_true_eq]
    exact (correct_instance hb).symm
  · rw [reject (by simp [cliqueToDensest, hb])]
    exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to MAXIMUM SUBFOREST.** The reduction is polynomial-time and preserves the
decision on every bit string.

For the underlying NP-hardness result: Shamir and Tsur (1998), Section 1.1 (hardness); membership
in NP as in the module docstring. -/
public theorem satDec_polyManyOneRed_maximumSubforest :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec maximumSubforestDec := by
  obtain ⟨F, hF, hf⟩ := poly_build
  exact satDec_polyManyOneRed_cliqueDec.trans (cliqueDec_polyManyOneRed_indSetDec.trans
    (indSetDec_polyManyOneRed_vertexCoverDec.trans ⟨reduce F, poly_reduce hF, reduce_correct hf⟩))

end MetaMathlibExt.Complexity.NPComplete.MaximumSubforest
