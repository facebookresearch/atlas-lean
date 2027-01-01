/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.TreeGeom

/-!
# The colouring of `ℓ`-vertices

Roch–Sly (§5.3) colour the vertices of `T⁰` on `ℓ`-levels from the bottom up: such a vertex is
*green* if at most one of its `ℓ`-children (leaves above the next level counted with
multiplicity) is not green and the resulting cluster (the subtree below it with its non-green
`ℓ`-children removed) has the same leaf metric in `T#`, *red* if at most one `ℓ`-child is not
green but the cluster does not match, and *yellow* otherwise. Here the colouring is computed by
recursion on a rooted tree, with a predicate `M` on leaf sets standing for the matching
condition; the cluster of a green vertex is locally `(ℓ, 1)`-dense.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*}

-- Two optional pruned children joined below a vertex.
def comb (a : ℝ) (L : Option (RTreeU X)) (b : ℝ) (R : Option (RTreeU X)) : Option (RTreeU X) :=
  match L, R with
  | some l, some r => some (.node a l b r)
  | some l, none => some (.unary a l)
  | none, some r => some (.unary b r)
  | none, none => none

variable [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

/- The green-pruned subtree at offset `r` (`r` levels down to the next `ℓ`-level; `r = ℓ` at a
vertex on an `ℓ`-level): every non-green `ℓ`-vertex is removed with its subtree, and a vertex on
an `ℓ`-level is kept exactly when it is green. -/
def gp : ℕ → RTree X → Option (RTreeU X)
  | _, .leaf x => some (.leaf x)
  | r, .node a l b t =>
      if r = ℓ then
        (comb a (gp (nextR ℓ r) l) b (gp (nextR ℓ r) t)).filter
          fun p => decide (2 ^ ℓ - 1 ≤ cnt p ℓ ∧ M p.labels.toFinset)
      else comb a (gp (nextR ℓ r) l) b (gp (nextR ℓ r) t)

variable {ℓ M}

omit [DecidableEq X] in
theorem denseOff_comb {a b : ℝ} {L R : Option (RTreeU X)} {r : ℕ} {p : RTreeU X}
    (h : comb a L b R = some p) (hL : ∀ l, L = some l → DenseOff ℓ 1 (nextR ℓ r) l)
    (hR : ∀ t, R = some t → DenseOff ℓ 1 (nextR ℓ r) t)
    (hc : r = ℓ → 2 ^ ℓ - 1 ≤ cnt p ℓ) : DenseOff ℓ 1 r p := by
  rcases L with _ | l <;> rcases R with _ | t <;> simp only [comb, Option.some.injEq,
    reduceCtorEq] at h
  · subst h; exact ⟨hc, hR t rfl⟩
  · subst h; exact ⟨hc, hL l rfl⟩
  · subst h; exact ⟨hc, hL l rfl, hR t rfl⟩

/- **Green clusters are locally `(ℓ, 1)`-dense.** -/
theorem denseOff_gp {r : ℕ} {t : RTree X} {p : RTreeU X} (h : gp ℓ M r t = some p) :
    DenseOff ℓ 1 r p := by
  induction t generalizing r p with
  | leaf x => simp only [gp, Option.some.injEq] at h; subst h; trivial
  | node a l b t ihl ihr =>
    simp only [gp] at h
    split_ifs at h with hr
    · obtain ⟨hp, hpc⟩ := Option.filter_eq_some_iff.mp h
      simp only [decide_eq_true_eq] at hpc
      exact denseOff_comb hp (fun l' hl => ihl hl) (fun t' ht => ihr ht) fun _ => hpc.1
    · exact denseOff_comb h (fun l' hl => ihl hl) (fun t' ht => ihr ht) fun h' => absurd h' hr

theorem locDense_gp {t : RTree X} {p : RTreeU X} (h : gp ℓ M ℓ t = some p) : LocDense ℓ 1 p :=
  denseOff_gp h

/- The cluster of a green vertex on an `ℓ`-level matches. -/
theorem gp_match {a b : ℝ} {l t : RTree X} {p : RTreeU X}
    (h : gp ℓ M ℓ (.node a l b t) = some p) : M p.labels.toFinset ∧ 2 ^ ℓ - 1 ≤ cnt p ℓ := by
  simp only [gp, ite_true] at h
  obtain ⟨-, hpc⟩ := Option.filter_eq_some_iff.mp h
  simp only [decide_eq_true_eq] at hpc
  exact ⟨hpc.2, hpc.1⟩

/-! ### Clusters as pruned subtrees -/

omit [DecidablePred M] in
theorem prune_congr {S S' : Finset X} {t : RTree X}
    (h : ∀ x ∈ rtreeLeafset t, x ∈ S ↔ x ∈ S') : prune S t = prune S' t := by
  induction t with
  | leaf x =>
    have hx := h x (by simp [rtreeLeafset, RTree.leaves])
    simp only [prune, hx]
  | node a l b r ihl ihr =>
    rw [rtreeLeafset_node] at h
    simp only [prune]
    rw [ihl fun x hx => h x (Finset.mem_union_left _ hx),
      ihr fun x hx => h x (Finset.mem_union_right _ hx)]

theorem gp_labels_subset {r : ℕ} {t : RTree X} {p : RTreeU X} (h : gp ℓ M r t = some p) :
    p.labels.toFinset ⊆ rtreeLeafset t := by
  induction t generalizing r p with
  | leaf x =>
    simp only [gp, Option.some.injEq] at h; subst h
    simp [RTreeU.labels, RTreeU.leaves, rtreeLeafset, RTree.leaves]
  | node a l b t ihl ihr =>
    have key : ∀ q, comb a (gp ℓ M (nextR ℓ r) l) b (gp ℓ M (nextR ℓ r) t) = some q →
        q.labels.toFinset ⊆ rtreeLeafset (.node a l b t) := by
      intro q hq
      rw [rtreeLeafset_node]
      rcases hl : gp ℓ M (nextR ℓ r) l with _ | l' <;>
        rcases ht : gp ℓ M (nextR ℓ r) t with _ | t' <;>
        rw [hl, ht] at hq <;> simp only [comb, Option.some.injEq, reduceCtorEq] at hq <;> subst hq
      · rw [RTreeU.labels_unary]; exact (ihr ht).trans Finset.subset_union_right
      · rw [RTreeU.labels_unary]; exact (ihl hl).trans Finset.subset_union_left
      · rw [RTreeU.labels_node, List.toFinset_append]
        exact Finset.union_subset_union (ihl hl) (ihr ht)
    simp only [gp] at h
    split_ifs at h
    · exact key p (Option.filter_eq_some_iff.mp h).1
    · exact key p h

/- **A green-pruned subtree is the subtree pruned to its own leaves.** -/
theorem gp_prune {r : ℕ} {t : RTree X} (hnd : (t.leaves.map Prod.fst).Nodup) {p : RTreeU X}
    (h : gp ℓ M r t = some p) : prune p.labels.toFinset t = some p := by
  induction t generalizing r p with
  | leaf x =>
    simp only [gp, Option.some.injEq] at h; subst h
    simp [prune, RTreeU.labels, RTreeU.leaves]
  | node a l b t ihl ihr =>
    have hndl : (l.leaves.map Prod.fst).Nodup := by
      rw [leaves_node_map_fst] at hnd; exact hnd.of_append_left
    have hndt : (t.leaves.map Prod.fst).Nodup := by
      rw [leaves_node_map_fst] at hnd; exact hnd.of_append_right
    have hdis : Disjoint (rtreeLeafset l) (rtreeLeafset t) := by
      rw [leaves_node_map_fst, List.nodup_append] at hnd
      rw [Finset.disjoint_left]
      intro x hx hx'
      exact hnd.2.2 x (List.mem_toFinset.mp hx) x (List.mem_toFinset.mp hx') rfl
    have key : ∀ q, comb a (gp ℓ M (nextR ℓ r) l) b (gp ℓ M (nextR ℓ r) t) = some q →
        prune q.labels.toFinset (.node a l b t) = some q := by
      intro q hq
      simp only [prune]
      rcases hl : gp ℓ M (nextR ℓ r) l with _ | l' <;>
        rcases ht : gp ℓ M (nextR ℓ r) t with _ | t' <;>
        rw [hl, ht] at hq <;> simp only [comb, Option.some.injEq, reduceCtorEq] at hq <;> subst hq
      · rw [RTreeU.labels_unary]
        have h1 : prune t'.labels.toFinset l = none := by
          rw [prune_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.disjoint_left.mp hdis hx.2 (gp_labels_subset ht hx.1)
        rw [h1, ihr hndt ht]
      · rw [RTreeU.labels_unary]
        have h1 : prune l'.labels.toFinset t = none := by
          rw [prune_eq_none_iff, Finset.eq_empty_iff_forall_notMem]
          intro x hx
          rw [Finset.mem_inter] at hx
          exact Finset.disjoint_left.mp hdis (gp_labels_subset hl hx.1) hx.2
        rw [h1, ihl hndl hl]
      · rw [RTreeU.labels_node, List.toFinset_append]
        have e1 : prune (l'.labels.toFinset ∪ t'.labels.toFinset) l = prune l'.labels.toFinset l :=
          prune_congr fun x hx => by
            simp only [Finset.mem_union]
            constructor
            · rintro (h' | h')
              · exact h'
              · exact absurd (gp_labels_subset ht h') (Finset.disjoint_left.mp hdis hx)
            · exact Or.inl
        have e2 : prune (l'.labels.toFinset ∪ t'.labels.toFinset) t = prune t'.labels.toFinset t :=
          prune_congr fun x hx => by
            simp only [Finset.mem_union]
            constructor
            · rintro (h' | h')
              · exact absurd hx (Finset.disjoint_left.mp hdis (gp_labels_subset hl h'))
              · exact h'
            · exact Or.inr
        rw [e1, e2, ihl hndl hl, ihr hndt ht]
    simp only [gp] at h
    split_ifs at h
    · exact key p (Option.filter_eq_some_iff.mp h).1
    · exact key p h

/-! ### Counting colours -/

variable (ℓ M) in
-- The would-be cluster below a vertex at offset `r`.
def wb (r : ℕ) (a : ℝ) (l : RTree X) (b : ℝ) (t : RTree X) : Option (RTreeU X) :=
  comb a (gp ℓ M (nextR ℓ r) l) b (gp ℓ M (nextR ℓ r) t)

variable (ℓ M) in
-- A vertex on an `ℓ`-level whose would-be cluster keeps all but at most one `ℓ`-child.
def full (r : ℕ) (a : ℝ) (l : RTree X) (b : ℝ) (t : RTree X) : Prop :=
  ∃ p, wb ℓ M r a l b t = some p ∧ 2 ^ ℓ - 1 ≤ cnt p ℓ

variable (ℓ M) in
-- Red: full but not matching.
def isRed (r : ℕ) (a : ℝ) (l : RTree X) (b : ℝ) (t : RTree X) : Prop :=
  r = ℓ ∧ ∃ p, wb ℓ M r a l b t = some p ∧ 2 ^ ℓ - 1 ≤ cnt p ℓ ∧ ¬M p.labels.toFinset

variable (ℓ M) in
-- Yellow: not full.
def isYellow (r : ℕ) (a : ℝ) (l : RTree X) (b : ℝ) (t : RTree X) : Prop :=
  r = ℓ ∧ ¬full ℓ M r a l b t

variable (ℓ M) in
noncomputable def nR : ℕ → RTree X → ℕ
  | _, .leaf _ => 0
  | r, .node a l b t =>
      (open scoped Classical in if isRed ℓ M r a l b t then 1 else 0) +
        nR (nextR ℓ r) l + nR (nextR ℓ r) t

variable (ℓ M) in
noncomputable def nY : ℕ → RTree X → ℕ
  | _, .leaf _ => 0
  | r, .node a l b t =>
      (open scoped Classical in if isYellow ℓ M r a l b t then 1 else 0) +
        nY (nextR ℓ r) l + nY (nextR ℓ r) t

variable (ℓ M) in
-- The non-green vertices on the first `ℓ`-level met going down (the subtree root included
-- when it is on an `ℓ`-level).
noncomputable def ngTop : ℕ → RTree X → ℕ
  | _, .leaf _ => 0
  | r, .node a l b t =>
      if r = ℓ then (open scoped Classical in if (gp ℓ M ℓ (.node a l b t)).isSome then 0 else 1)
      else ngTop (nextR ℓ r) l + ngTop (nextR ℓ r) t

-- The depth below the current vertex of the next `ℓ`-level, `0` on an `ℓ`-level.
def dep (ℓ r : ℕ) : ℕ := if r = ℓ then 0 else r

theorem nextR_mem {ℓ r : ℕ} (hℓ : 1 ≤ ℓ) (h1 : 1 ≤ r) (h2 : r ≤ ℓ) :
    1 ≤ nextR ℓ r ∧ nextR ℓ r ≤ ℓ := by
  unfold nextR; split_ifs <;> omega

omit [DecidableEq X] in
theorem cnt_comb (a b : ℝ) (L R : Option (RTreeU X)) (j : ℕ) :
    (comb a L b R).elim 0 (fun p => cnt p (j + 1)) =
      L.elim 0 (fun p => cnt p j) + R.elim 0 (fun p => cnt p j) := by
  rcases L with _ | l <;> rcases R with _ | r <;> simp [comb, cnt]

/- **Mass balance**: the surviving `ℓ`-level mass and the removed vertices add up. -/
theorem mass_balance (hℓ : 1 ≤ ℓ) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ ℓ) (t : RTree X) :
    (gp ℓ M r t).elim 0 (fun p => cnt p (dep ℓ r)) + ngTop ℓ M r t = 2 ^ dep ℓ r := by
  induction t generalizing r with
  | leaf x => simp [gp, ngTop, cnt]
  | node a l b t ihl ihr =>
    by_cases hr : r = ℓ
    · subst hr
      simp only [ngTop, ite_true, dep]
      rcases h : gp r M r (.node a l b t) with _ | p
      · simp
      · simp [cnt_zero]
    · obtain ⟨n1, n2⟩ := nextR_mem hℓ h1 h2
      have hd : dep ℓ r = dep ℓ (nextR ℓ r) + 1 := by
        unfold dep nextR; split_ifs <;> omega
      simp only [gp, hr, ite_false, ngTop]
      rw [hd, cnt_comb, pow_succ]
      have := ihl n1 n2
      have := ihr n1 n2
      omega

theorem gp_isSome_iff {a b : ℝ} {l t : RTree X} :
    (gp ℓ M ℓ (.node a l b t)).isSome ↔
      ∃ p, wb ℓ M ℓ a l b t = some p ∧ 2 ^ ℓ - 1 ≤ cnt p ℓ ∧ M p.labels.toFinset := by
  simp only [gp, ite_true, wb]
  constructor
  · intro h
    obtain ⟨p, hp⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨h1, h2⟩ := Option.filter_eq_some_iff.mp hp
    simp only [decide_eq_true_eq] at h2
    exact ⟨p, h1, h2⟩
  · rintro ⟨p, h1, h2, h3⟩
    rw [Option.isSome_iff_exists]
    exact ⟨p, Option.filter_eq_some_iff.mpr ⟨h1, by simp [h2, h3]⟩⟩

/- **At most as many yellow vertices as red ones** (Roch–Sly, Claim 5.3): each yellow vertex
has at least two non-green `ℓ`-children. -/
theorem nY_add_ngTop_le (hℓ : 1 ≤ ℓ) {r : ℕ} (h1 : 1 ≤ r) (h2 : r ≤ ℓ) (t : RTree X) :
    nY ℓ M r t + ngTop ℓ M r t ≤ nR ℓ M r t := by
  classical
  induction t generalizing r with
  | leaf x => simp [nY, ngTop, nR]
  | node a l b t ihl ihr =>
    obtain ⟨n1, n2⟩ := nextR_mem hℓ h1 h2
    have il := ihl n1 n2
    have ir := ihr n1 n2
    by_cases hr : r = ℓ
    · subst hr
      have ml := mass_balance hℓ n1 n2 l (M := M)
      have mr := mass_balance hℓ n1 n2 t (M := M)
      have hdep : dep r (nextR r r) + 1 = r := by unfold dep nextR; split_ifs <;> omega
      have hcnt : (wb r M r a l b t).elim 0 (fun p => cnt p r) + ngTop r M (nextR r r) l +
          ngTop r M (nextR r r) t = 2 ^ r := by
        have e1 := cnt_comb a b (gp r M (nextR r r) l) (gp r M (nextR r r) t) (dep r (nextR r r))
        rw [hdep] at e1
        have e2 : 2 ^ r = 2 ^ dep r (nextR r r) * 2 := by rw [← pow_succ, hdep]
        unfold wb
        rw [e1, e2]
        omega
      simp only [nY, nR, ngTop, ite_true]
      by_cases hg : (gp r M r (.node a l b t)).isSome
      · obtain ⟨p, hp, hc, hM⟩ := gp_isSome_iff.mp hg
        have nred : ¬isRed r M r a l b t := by
          rintro ⟨-, q, hq, -, hq'⟩; rw [hp] at hq; cases hq; exact hq' hM
        have nyel : ¬isYellow r M r a l b t := by
          rintro ⟨-, hf⟩; exact hf ⟨p, hp, hc⟩
        simp only [hg, nred, nyel, ite_true, ite_false]
        omega
      · simp only [hg, Bool.false_eq_true, ite_false]
        by_cases hred : isRed r M r a l b t
        · have nyel : ¬isYellow r M r a l b t := by
            rintro ⟨-, hf⟩; obtain ⟨-, q, hq, hc, -⟩ := hred; exact hf ⟨q, hq, hc⟩
          simp only [hred, nyel, ite_true, ite_false]
          omega
        · have hyel : isYellow r M r a l b t := by
            refine ⟨rfl, fun ⟨q, hq, hc⟩ => ?_⟩
            by_cases hM : M q.labels.toFinset
            · exact hg (gp_isSome_iff.mpr ⟨q, hq, hc, hM⟩)
            · exact hred ⟨rfl, q, hq, hc, hM⟩
          simp only [hred, hyel, ite_true, ite_false]
          -- at least two non-green `ℓ`-children
          have hk : 2 ≤ ngTop r M (nextR r r) l + ngTop r M (nextR r r) t := by
            obtain ⟨-, hf⟩ := hyel
            rcases hw : wb r M r a l b t with _ | q
            · rw [hw] at hcnt
              simp only [Option.elim] at hcnt
              have : 2 ≤ 2 ^ r := by
                calc 2 = 2 ^ 1 := by norm_num
                  _ ≤ 2 ^ r := Nat.pow_le_pow_right (by norm_num) hℓ
              omega
            · rw [hw] at hcnt
              simp only [Option.elim] at hcnt
              have : cnt q r < 2 ^ r - 1 := by
                by_contra hc; push Not at hc; exact hf ⟨q, hw, hc⟩
              omega
          omega
    · simp only [nY, nR, ngTop, hr, ite_false]
      have : ¬isRed ℓ M r a l b t := fun h => hr h.1
      have : ¬isYellow ℓ M r a l b t := fun h => hr h.1
      simp only [*, ite_false]
      omega

/-! ### The colouring by addresses -/

-- The offset of a vertex at depth `d` (the virtual root, above the root edge, at depth `0`).
def offs (ℓ d : ℕ) : ℕ := ℓ - d % ℓ

theorem offs_succ (hℓ : 1 ≤ ℓ) (d : ℕ) : offs ℓ (d + 1) = nextR ℓ (offs ℓ d) := by
  unfold offs nextR
  have hk := Nat.mod_lt d (by omega : 0 < ℓ)
  rcases Nat.lt_or_ge 1 ℓ with h | h
  · have h1 : (d + 1) % ℓ = (d % ℓ + 1) % ℓ := by rw [Nat.add_mod, Nat.mod_eq_of_lt h]
    rcases (show d % ℓ + 1 = ℓ ∨ d % ℓ + 1 < ℓ by omega) with h2 | h2
    · rw [h1, h2, Nat.mod_self]; split_ifs <;> omega
    · rw [h1, Nat.mod_eq_of_lt h2]; split_ifs <;> omega
  · have : ℓ = 1 := by omega
    subst this; simp [Nat.mod_one]

theorem offs_mem (hℓ : 1 ≤ ℓ) (d : ℕ) : 1 ≤ offs ℓ d ∧ offs ℓ d ≤ ℓ := by
  unfold offs; have := Nat.mod_lt d (by omega : 0 < ℓ); omega

theorem offs_eq_iff (hℓ : 1 ≤ ℓ) (d : ℕ) : offs ℓ d = ℓ ↔ d % ℓ = 0 := by
  unfold offs; have := Nat.mod_lt d (by omega : 0 < ℓ); omega

variable (ℓ M) in
/- The green-pruned subtree at a vertex of `T`. -/
def gpA (T : UTree X) (a : List Bool) : Option (RTreeU X) :=
  (usub T a).bind (gp ℓ M (offs ℓ a.length))

omit [DecidableEq X] in
theorem usub_append_node {T : UTree X} {a : List Bool} {x y : ℝ} {l r : RTree X}
    (h : usub T a = some (.node x l y r)) :
    usub T (a ++ [false]) = some l ∧ usub T (a ++ [true]) = some r := by
  rcases a with _ | ⟨c, p⟩
  · simp [usub] at h
  · cases c <;> simp only [usub, List.cons_append, rsub_append] at h ⊢ <;>
      simp [h, rsub, rsub_nil]

theorem gpA_node (hℓ : 1 ≤ ℓ) {T : UTree X} {a : List Bool} {x y : ℝ} {l r : RTree X}
    (h : usub T a = some (.node x l y r)) :
    gpA ℓ M T a = if offs ℓ a.length = ℓ then
        (comb x (gpA ℓ M T (a ++ [false])) y (gpA ℓ M T (a ++ [true]))).filter
          fun p => decide (2 ^ ℓ - 1 ≤ cnt p ℓ ∧ M p.labels.toFinset)
      else comb x (gpA ℓ M T (a ++ [false])) y (gpA ℓ M T (a ++ [true])) := by
  obtain ⟨hl, hr⟩ := usub_append_node h
  simp only [gpA, h, hl, hr, Option.bind_some, List.length_append, List.length_singleton,
    offs_succ hℓ, gp]

/-! ### Maximal clusters -/

variable (ℓ M) in
/- The maximal clusters of a subtree at offset `r` whose position is `pre`, with `cut` telling
whether the subtree root is cut off from the cluster above it (the root of a maximal cluster is a
green vertex on an `ℓ`-level, or a leaf, whose `ℓ`-ancestor is not green). -/
def mcl : Bool → ℕ → List Bool → RTree X → List (List Bool × RTreeU X)
  | cut, _, pre, .leaf x => if cut then [(pre, .leaf x)] else []
  | cut, r, pre, .node a l b t =>
      if r = ℓ then
        match gp ℓ M ℓ (.node a l b t) with
        | some p => (if cut then [(pre, p)] else []) ++
            (mcl false (nextR ℓ r) (pre ++ [false]) l ++ mcl false (nextR ℓ r) (pre ++ [true]) t)
        | none => mcl true (nextR ℓ r) (pre ++ [false]) l ++ mcl true (nextR ℓ r) (pre ++ [true]) t
      else mcl cut (nextR ℓ r) (pre ++ [false]) l ++ mcl cut (nextR ℓ r) (pre ++ [true]) t

-- The labels of an optional pruned tree.
def oLabels (o : Option (RTreeU X)) : List X := o.elim [] RTreeU.labels

-- All labels of a list of clusters.
def clLabels (L : List (List Bool × RTreeU X)) : List X := (L.map fun c => c.2.labels).flatten

omit [DecidableEq X] in
@[simp] theorem clLabels_append (L L' : List (List Bool × RTreeU X)) :
    clLabels (L ++ L') = clLabels L ++ clLabels L' := by
  simp [clLabels]

omit [DecidableEq X] in
@[simp] theorem clLabels_cons (c : List Bool × RTreeU X) (L : List (List Bool × RTreeU X)) :
    clLabels (c :: L) = c.2.labels ++ clLabels L := by
  simp [clLabels]

omit [DecidableEq X] in
@[simp] theorem clLabels_nil : clLabels ([] : List (List Bool × RTreeU X)) = [] := rfl

omit [DecidableEq X] in
@[simp] theorem oLabels_some (p : RTreeU X) : oLabels (some p) = p.labels := rfl

omit [DecidableEq X] in
@[simp] theorem oLabels_none : oLabels (none : Option (RTreeU X)) = [] := rfl

omit [DecidableEq X] in
theorem oLabels_comb (a b : ℝ) (L R : Option (RTreeU X)) :
    oLabels (comb a L b R) = oLabels L ++ oLabels R := by
  rcases L with _ | l <;> rcases R with _ | r <;>
    simp [comb, oLabels, RTreeU.labels_unary, RTreeU.labels_node]

/- **The maximal clusters partition the leaves.** -/
theorem mcl_perm (cut : Bool) (r : ℕ) (pre : List Bool) (t : RTree X) :
    (((if cut then [] else oLabels (gp ℓ M r t)) ++ clLabels (mcl ℓ M cut r pre t) : List X) :
      Multiset X) = ((t.leaves.map Prod.fst : List X) : Multiset X) := by
  induction t generalizing cut r pre with
  | leaf x =>
    cases cut <;> simp [mcl, gp, clLabels, oLabels, RTreeU.labels, RTreeU.leaves, RTree.leaves]
  | node a l b t ihl ihr =>
    have hl1 := ihl true (nextR ℓ r) (pre ++ [false])
    have hr1 := ihr true (nextR ℓ r) (pre ++ [true])
    have hl0 := ihl false (nextR ℓ r) (pre ++ [false])
    have hr0 := ihr false (nextR ℓ r) (pre ++ [true])
    simp only [ite_true, List.nil_append, Bool.false_eq_true, ite_false,
      ← Multiset.coe_add] at hl1 hr1 hl0 hr0
    have hcomb := oLabels_comb a b (gp ℓ M (nextR ℓ r) l) (gp ℓ M (nextR ℓ r) t)
    rw [leaves_node_map_fst]
    by_cases hr : r = ℓ
    · subst hr
      rcases hg : gp r M r (.node a l b t) with _ | p
      · have e : mcl r M cut r pre (.node a l b t) =
            mcl r M true (nextR r r) (pre ++ [false]) l ++
              mcl r M true (nextR r r) (pre ++ [true]) t := by
          simp only [mcl, ite_true, hg]
        rw [e]
        cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true, oLabels_none,
          List.nil_append, clLabels_append, ← Multiset.coe_add] <;>
          rw [← hl1, ← hr1]
      · have hp : comb a (gp r M (nextR r r) l) b (gp r M (nextR r r) t) = some p := by
          simp only [gp, ite_true] at hg; exact (Option.filter_eq_some_iff.mp hg).1
        have hlab :
            p.labels = oLabels (gp r M (nextR r r) l) ++ oLabels (gp r M (nextR r r) t) := by
          rw [hp] at hcomb; simpa [oLabels] using hcomb
        have e : mcl r M cut r pre (.node a l b t) = (if cut then [(pre, p)] else []) ++
            (mcl r M false (nextR r r) (pre ++ [false]) l ++
              mcl r M false (nextR r r) (pre ++ [true]) t) := by
          simp only [mcl, ite_true, hg]
        rw [e]
        cases cut <;> simp only [Bool.false_eq_true, ite_false, ite_true, oLabels_some,
          List.nil_append, clLabels_append, clLabels_cons, clLabels_nil, List.append_nil,
          ← Multiset.coe_add, hlab] <;> rw [← hl0, ← hr0] <;> abel
    · have e : mcl ℓ M cut r pre (.node a l b t) = mcl ℓ M cut (nextR ℓ r) (pre ++ [false]) l ++
          mcl ℓ M cut (nextR ℓ r) (pre ++ [true]) t := by
        simp only [mcl, hr, ite_false]
      have eg : gp ℓ M r (.node a l b t) =
          comb a (gp ℓ M (nextR ℓ r) l) b (gp ℓ M (nextR ℓ r) t) := by
        simp only [gp, hr, ite_false]
      rw [e]
      cases cut
      · simp only [Bool.false_eq_true, ite_false, eg, hcomb, clLabels_append, ← Multiset.coe_add]
        rw [← hl0, ← hr0]
        abel
      · simp only [ite_true, List.nil_append, clLabels_append, ← Multiset.coe_add]
        rw [← hl1, ← hr1]

/- **Each maximal cluster is the green-pruned subtree at its root**, a vertex on an `ℓ`-level
or a leaf. -/
theorem mem_mcl {cut : Bool} {r : ℕ} {pre : List Bool} {t : RTree X} {c : List Bool}
    {p : RTreeU X} (h : (c, p) ∈ mcl ℓ M cut r pre t) :
    ∃ q s, c = pre ++ q ∧ rsub t q = some s ∧ gp ℓ M ((nextR ℓ)^[q.length] r) s = some p ∧
      ((nextR ℓ)^[q.length] r = ℓ ∨ ∃ x, s = .leaf x) := by
  induction t generalizing cut r pre with
  | leaf x =>
    simp only [mcl] at h
    split_ifs at h
    · simp only [List.mem_singleton, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], .leaf x, by simp, rsub_nil _, by simp [gp], Or.inr ⟨x, rfl⟩⟩
    · simp at h
  | node a l b t ihl ihr =>
    have kid : ∀ cut', (c, p) ∈ mcl ℓ M cut' (nextR ℓ r) (pre ++ [false]) l ++
        mcl ℓ M cut' (nextR ℓ r) (pre ++ [true]) t → ∃ q s, c = pre ++ q ∧
        rsub (.node a l b t) q = some s ∧ gp ℓ M ((nextR ℓ)^[q.length] r) s = some p ∧
        ((nextR ℓ)^[q.length] r = ℓ ∨ ∃ x, s = .leaf x) := by
      intro cut' hm
      rcases List.mem_append.mp hm with hm | hm
      · obtain ⟨q, s, rfl, hs, hg, hc⟩ := ihl hm
        refine ⟨false :: q, s, by simp, hs, ?_, ?_⟩ <;>
          simp only [List.length_cons, Function.iterate_succ_apply] <;> assumption
      · obtain ⟨q, s, rfl, hs, hg, hc⟩ := ihr hm
        refine ⟨true :: q, s, by simp, hs, ?_, ?_⟩ <;>
          simp only [List.length_cons, Function.iterate_succ_apply] <;> assumption
    by_cases hr : r = ℓ
    · subst hr
      rcases hg : gp r M r (.node a l b t) with _ | p'
      · have e : mcl r M cut r pre (.node a l b t) =
            mcl r M true (nextR r r) (pre ++ [false]) l ++
              mcl r M true (nextR r r) (pre ++ [true]) t := by
          simp only [mcl, ite_true, hg]
        rw [e] at h; exact kid true h
      · have e : mcl r M cut r pre (.node a l b t) = (if cut then [(pre, p')] else []) ++
            (mcl r M false (nextR r r) (pre ++ [false]) l ++
              mcl r M false (nextR r r) (pre ++ [true]) t) := by
          simp only [mcl, ite_true, hg]
        rw [e] at h
        rcases List.mem_append.mp h with hm | hm
        · cases cut
          · simp at hm
          · simp only [ite_true, List.mem_singleton, Prod.mk.injEq] at hm
            obtain ⟨rfl, rfl⟩ := hm
            exact ⟨[], _, by simp, rsub_nil _, hg, Or.inl rfl⟩
        · exact kid false hm
    · have e : mcl ℓ M cut r pre (.node a l b t) = mcl ℓ M cut (nextR ℓ r) (pre ++ [false]) l ++
          mcl ℓ M cut (nextR ℓ r) (pre ++ [true]) t := by
        simp only [mcl, hr, ite_false]
      rw [e] at h; exact kid cut h

theorem iterate_nextR (hℓ : 1 ≤ ℓ) (k : ℕ) : (nextR ℓ)^[k] ℓ = offs ℓ k := by
  induction k with
  | zero => simp [offs]
  | succ k ih => rw [Function.iterate_succ_apply', ih, offs_succ hℓ]

-- The tree rooted at the virtual root above the root edge.
def root0 (T : UTree X) : RTree X := .node 0 T.left T.len T.right

omit [DecidableEq X] in
theorem rsub_root0 (T : UTree X) {q : List Bool} (hq : q ≠ []) : rsub (root0 T) q = usub T q := by
  rcases q with _ | ⟨c, q⟩
  · exact absurd rfl hq
  · cases c <;> rfl

variable (ℓ M) in
-- The maximal clusters of a tree.
def clusters (T : UTree X) : List (List Bool × RTreeU X) := mcl ℓ M true ℓ [] (root0 T)

/- **A maximal cluster below the root** is the test subtree at its root with its own leaves,
locally `(ℓ, 1)`-dense, matching, and rooted at a vertex on an `ℓ`-level or at a leaf. -/
theorem mem_clusters (hℓ : 1 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {c : List Bool}
    {p : RTreeU X} (h : (c, p) ∈ clusters ℓ M T) (hc : c ≠ []) :
    gpA ℓ M T c = some p ∧ testTree T c p.labels.toFinset = some p ∧ LocDense ℓ 1 p ∧
      (c.length % ℓ = 0 ∨ ∃ x, usub T c = some (.leaf x)) := by
  obtain ⟨q, s, hcq, hs, hg, hcase⟩ := mem_mcl h
  simp only [List.nil_append] at hcq
  subst hcq
  rw [rsub_root0 T hc] at hs
  rw [iterate_nextR hℓ] at hg hcase
  have hgA : gpA ℓ M T c = some p := by simp [gpA, hs, hg]
  have hnds : (s.leaves.map Prod.fst).Nodup := usub_labels_nodup hnd hs
  refine ⟨hgA, ?_, ?_, ?_⟩
  · simp only [testTree, hs, Option.bind_some]; exact gp_prune hnds hg
  · rcases hcase with h' | ⟨x, rfl⟩
    · rw [h'] at hg; exact locDense_gp hg
    · simp only [gp, Option.some.injEq] at hg; subst hg; trivial
  · rcases hcase with h' | ⟨x, rfl⟩
    · exact Or.inl ((offs_eq_iff hℓ _).mp h')
    · exact Or.inr ⟨x, hs⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
