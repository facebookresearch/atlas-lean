/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.Descent

/-!
# Test panels at red vertices

A red vertex is an `ℓ`-vertex keeping all but at most one of its `ℓ`-children whose leaves do not
match, while those of each `ℓ`-child's cluster do. Two leaves of different child clusters at
different distances in the two trees give, when the two clusters have split-disjoint images, a
raw panel within a bounded number of levels below the red vertex.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

theorem gpA_usub {T : UTree X} {w : List Bool} {W : RTreeU X} (h : gpA ℓ M T w = some W) :
    ∃ t, usub T w = some t ∧ gp ℓ M (offs ℓ w.length) t = some W := by
  simp only [gpA] at h
  rcases ht : usub T w with _ | t
  · rw [ht] at h; simp at h
  · rw [ht] at h; exact ⟨t, rfl, h⟩

/- The pruned subtree at a vertex is nonempty if it is at a descendant with no `ℓ`-level
from the vertex down to the parent of the descendant. -/
theorem gpA_prefix_some (hℓ : 1 ≤ ℓ) {T : UTree X} (w : List Bool) (s : List Bool) :
    ∀ {V : RTreeU X}, gpA ℓ M T (w ++ s) = some V →
      (s = [] ∨ (1 ≤ w.length % ℓ ∧ w.length % ℓ + s.length ≤ ℓ)) → w ≠ [] →
      ∃ W, gpA ℓ M T w = some W := by
  induction s using List.reverseRecOn with
  | nil => intro V hV _ _; exact ⟨V, by simpa using hV⟩
  | append_singleton s c ih =>
    intro V hV hs hw
    have hs' : 1 ≤ w.length % ℓ ∧ w.length % ℓ + s.length + 1 ≤ ℓ := by
      rcases hs with h | h
      · simp at h
      · simp only [List.length_append, List.length_singleton] at h; omega
    rw [← List.append_assoc] at hV
    have hne : w ++ s ≠ [] := by simp [hw]
    obtain ⟨t, ht⟩ : ∃ t, usub T (w ++ s) = some t := by
      have := usub_isSome_of_prefix (List.prefix_append (w ++ s) [c]) hne
        (by simp only [gpA] at hV
            rcases h' : usub T (w ++ s ++ [c]) with _ | u
            · rw [h'] at hV; simp at hV
            · rfl)
      exact Option.isSome_iff_exists.mp this
    have hpar : ∃ U, gpA ℓ M T (w ++ s) = some U := by
      rcases t with x | ⟨a, l, d, r⟩
      · exfalso
        have h2 : usub T (w ++ s ++ [c]) = none := usub_leaf_append ht (by simp)
        simp only [gpA, h2, Option.bind_none, reduceCtorEq] at hV
      · have hoffs : offs ℓ (w ++ s).length ≠ ℓ := by
          rw [Ne, offs_eq_iff hℓ, List.length_append, Nat.add_mod,
            Nat.mod_eq_of_lt (by omega : s.length < ℓ), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [gpA_node (M := M) hℓ ht]; simp only [hoffs, ite_false]
        cases c
        · rw [hV]; rcases gpA ℓ M T (w ++ s ++ [true]) with _ | v <;> simp [comb]
        · rw [hV]; rcases gpA ℓ M T (w ++ s ++ [false]) with _ | v <;> simp [comb]
    obtain ⟨U, hU⟩ := hpar
    exact ih hU (by
      rcases Nat.eq_zero_or_pos s.length with h0 | h0
      · left; exact List.eq_nil_of_length_eq_zero h0
      · right; omega) hw

theorem mod_succ_cases (hℓ : 1 ≤ ℓ) (d : ℕ) :
    ((d + 1) % ℓ = d % ℓ + 1 ∧ d % ℓ + 1 < ℓ) ∨ ((d + 1) % ℓ = 0 ∧ d % ℓ + 1 = ℓ) := by
  have hlt := Nat.mod_lt d (by omega : 0 < ℓ)
  have e : d + 1 = (d % ℓ + 1) + ℓ * (d / ℓ) := by have := Nat.div_add_mod d ℓ; linarith
  rcases Nat.lt_or_ge (d % ℓ + 1) ℓ with h | h
  · left; refine ⟨?_, h⟩; rw [e, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt h]
  · right
    have h' : d % ℓ + 1 = ℓ := by omega
    refine ⟨?_, h'⟩; rw [e, Nat.add_mul_mod_self_left, h', Nat.mod_self]

/- **Counting slots along a path**: the slots `m` levels below `w` other than those below its
descendant `v` number at most `2^m - 2^(m - j)`, for `v` exactly `j ≤ m` levels below `w` and no
`ℓ`-level strictly in between. -/
theorem cnt_desc (hℓ : 1 ≤ ℓ) {T : UTree X} (s : List Bool) :
    ∀ {w : List Bool} {W : RTreeU X} {m : ℕ}, gpA ℓ M T w = some W → s.length ≤ m →
      w.length % ℓ + m ≤ ℓ → ∀ {V : RTreeU X}, gpA ℓ M T (w ++ s) = some V →
        cnt W m + 2 ^ (m - s.length) ≤ 2 ^ m + cnt V (m - s.length) := by
  induction s with
  | nil =>
    intro w W m h _ _ V hV
    simp only [List.append_nil] at hV; rw [h] at hV; cases hV; simp; omega
  | cons b s ih =>
    intro w W m h hm hmo V hV
    obtain ⟨t, ht⟩ : ∃ t, usub T w = some t := by
      simp only [gpA] at h
      rcases ht : usub T w with _ | t
      · rw [ht] at h; simp at h
      · exact ⟨t, rfl⟩
    rcases t with x | ⟨a, l, c, r⟩
    · exfalso
      have h2 : usub T (w ++ b :: s) = none := usub_leaf_append ht (by simp)
      simp only [gpA, h2, Option.bind_none, reduceCtorEq] at hV
    · have hcomb : comb a (gpA ℓ M T (w ++ [false])) c (gpA ℓ M T (w ++ [true])) = some W := by
        rw [gpA_node (M := M) hℓ ht] at h
        split_ifs at h
        · exact (Option.filter_eq_some_iff.mp h).1
        · exact h
      simp only [List.length_cons] at hm ⊢
      obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
      have hV' : gpA ℓ M T ((w ++ [b]) ++ s) = some V := by simpa using hV
      have hres := mod_succ_cases ℓ hℓ w.length
      obtain ⟨Wb, hWb⟩ := gpA_prefix_some ℓ M hℓ (w ++ [b]) s hV' (by
        by_cases h0 : s = []
        · left; exact h0
        · right
          have := List.length_pos_of_ne_nil h0
          simp only [List.length_append, List.length_singleton]
          rcases hres with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega) (by simp)
      have hih := ih (m := m') hWb (by omega) (by
        simp only [List.length_append, List.length_singleton]
        rcases hres with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] <;> omega) hV'
      have hsub : m' + 1 - (s.length + 1) = m' - s.length := by omega
      rw [hsub]
      have hle : ∀ t : RTreeU X, cnt t m' ≤ 2 ^ m' := fun t => cnt_le_pow t m'
      have hW : cnt W (m' + 1) ≤ cnt Wb m' + 2 ^ m' := by
        rcases h0 : gpA ℓ M T (w ++ [false]) with _ | W0 <;>
          rcases h1 : gpA ℓ M T (w ++ [true]) with _ | W1 <;> rw [h0, h1] at hcomb <;>
          simp only [comb, Option.some.injEq, reduceCtorEq] at hcomb <;> subst hcomb <;>
          cases b <;> simp only [h0, h1, Option.some.injEq, reduceCtorEq] at hWb <;>
          subst hWb <;> simp only [cnt] <;> (try have := hle W0) <;> (try have := hle W1) <;>
          omega
      rw [pow_succ]
      omega

/- **No unary vertex high in a block**: below a green `ℓ`-vertex, within `ℓ - 2` levels, the
pruned subtrees are not unary. -/
theorem not_unary (hℓ : 2 ≤ ℓ) {T : UTree X} {u : List Bool} {U : RTreeU X}
    (hu : gpA ℓ M T u = some U) (hul : u.length % ℓ = 0) (hc : 2 ^ ℓ - 1 ≤ cnt U ℓ)
    {s : List Bool} (hs : s.length + 2 ≤ ℓ) {V : RTreeU X} (hV : gpA ℓ M T (u ++ s) = some V)
    (w : ℝ) (V' : RTreeU X) : V ≠ .unary w V' := by
  rintro rfl
  have h := cnt_desc ℓ M (by omega) s (m := ℓ) hu (by omega) (by omega) hV
  obtain ⟨k, hk⟩ : ∃ k, ℓ - s.length = k + 2 := ⟨ℓ - s.length - 2, by omega⟩
  rw [hk] at h
  simp only [cnt] at h
  have h1 := cnt_le_pow V' (k + 1)
  have h2 : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by rw [pow_succ]; ring
  have h3 : 2 ≤ 2 ^ (k + 1) := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h4 : 1 ≤ 2 ^ ℓ := Nat.one_le_two_pow
  omega

variable {T₀ T₁ : UTree X} (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
  (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w)
  (hL₀ : ∀ x : X, x ∈ T₀.labels) (hL₁ : ∀ x : X, x ∈ T₁.labels)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Bad candidates are shallow** when two good candidates have equal distances in the two
trees: a candidate `w` of the second piece, bad toward the first and incomparable with the good
`q'`, is within `d(p', q')` of the leaves below `q'` beyond `q'`. -/
theorem bad_shallow {S SZ : Finset X}
    (hMZ : ∀ y ∈ SZ, ∀ z ∈ SZ,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₁ : SplitDisj (SZ.image (uaddr T₁)) (S.image (uaddr T₁)))
    {p' p'₁ q' q'₁ w w₁ : List Bool} (hp : Cand T₀ T₁ S p' p'₁) (hq : Cand T₀ T₁ SZ q' q'₁)
    (hw : Cand T₀ T₁ SZ w w₁) (gp : Good₁ T₀ T₁ S SZ p' p'₁) (gq : Good₁ T₀ T₁ SZ S q' q'₁)
    (hG0 : edist T₀ p' q' = edist T₁ p'₁ q'₁) (bad : ¬Good₁ T₀ T₁ SZ S w w₁)
    (hinc : Incomp w q') {a b : X} (ha : a ∈ S) (hpa : p' <+: uaddr T₀ a) (hb : b ∈ SZ)
    (hqb : q' <+: uaddr T₀ b) :
    edist T₀ w (uaddr T₀ b) ≤ edist T₀ p' q' + edist T₀ q' (uaddr T₀ b) := by
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  simp only [Good₁, not_forall] at bad
  obtain ⟨b₀, hb₀, hwb₀, a₀, ha₀, hn⟩ := bad
  have hn' : ¬btw (uaddr T₁ b₀) w₁ (uaddr T₁ a) := fun k => hn (btw_uniform hSD₁
    (Finset.mem_image_of_mem _ hb₀) (hw.spanned₁ hL₁) (Finset.mem_image_of_mem _ ha)
    (Finset.mem_image_of_mem _ ha₀) k)
  have hwb : ¬w <+: uaddr T₀ b := not_prefix_of_incomp hinc hqb
  have k1 : btw (uaddr T₁ b₀) w₁ (uaddr T₁ b) := hw.btw₁ hpos₀ hpos₁ hL₀ hL₁ hMZ hb₀ hb hwb₀ hwb
  have k2 : btw (uaddr T₁ a) w₁ (uaddr T₁ b) := btw_of_not_btw k1 hn'
  have k3 : btw (uaddr T₁ a) p'₁ w₁ := hw.btw_of_all₁ hL₁ fun b' hb' => gp a ha hpa b' hb'
  have k4 : btw (uaddr T₁ a) p'₁ (uaddr T₁ b) := gp a ha hpa b hb
  have k5 : btw (uaddr T₁ b) q'₁ p'₁ := hp.btw_of_all₁ hL₁ fun a' ha' => gq b hb hqb a' ha'
  obtain ⟨tp1, htp1⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).2
  obtain ⟨tq1, htq1⟩ := Option.isSome_iff_exists.mp (hq.valid hL₀ hL₁).2
  obtain ⟨tw1, htw1⟩ := Option.isSome_iff_exists.mp (hw.valid hL₀ hL₁).2
  have ua := usub_uaddr (hL₁ a) (T := T₁)
  have ub := usub_uaddr (hL₁ b) (T := T₁)
  have e2 := edist_btw ua htw1 ub k2
  have e3 := edist_btw ua htp1 htw1 k3
  have e4 := edist_btw ua htp1 ub k4
  have e5 := edist_btw ub htq1 htp1 k5
  have dw := hw.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMZ hb
  have dq := hq.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMZ hb
  have nn : 0 ≤ edist T₁ p'₁ w₁ := Finset.sum_nonneg fun e _ => uw_nonneg hT₁ e
  rw [edist_comm T₁ (uaddr T₁ b) q'₁, edist_comm T₁ (uaddr T₁ b) p'₁, dq] at e5
  rw [dw] at e2
  rw [edist_comm T₁ p'₁ q'₁] at hG0
  linarith [edist_comm T₁ q'₁ p'₁]

omit [DecidableEq X] in
theorem usub_node_of_below {T : UTree X} {u v : List Bool} (huv : u <+: v) (hne : u ≠ v)
    (hu0 : u ≠ []) (hv : (usub T v).isSome) : ∃ a l c r, usub T u = some (.node a l c r) := by
  obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp (usub_isSome_of_prefix huv hu0 hv)
  rcases t with x | ⟨a, l, c, r⟩
  · exfalso
    have := eq_of_leaf_prefix ht huv hv
    exact hne this.symm
  · exact ⟨a, l, c, r, ht⟩

/- **Unary vertices of a cluster sit just above an `ℓ`-level.** -/
theorem unary_level (hℓ : 3 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {c : List Bool}
    {C : RTreeU X} (hc : gpA ℓ M T c = some C) (hcl : c.length % ℓ = 0) {v : List Bool}
    (hcv : c <+: v) {x : X} (hx : x ∈ C.labels) (hvx : v <+: uaddr T x) {V : RTreeU X}
    (hV : gpA ℓ M T v = some V) {w : ℝ} {V' : RTreeU X} (hun : V = .unary w V') :
    (v.length + 1) % ℓ = 0 := by
  have hℓ1 : 1 ≤ ℓ := by omega
  set r := v.length % ℓ with hr
  have hrl : r < ℓ := Nat.mod_lt _ (by omega)
  set u := v.take (v.length - r) with hu
  have huv : u <+: v := List.take_prefix _ _
  have hul : u.length = v.length - r := by rw [hu, List.length_take]; omega
  have hcu : c <+: u := by
    refine List.prefix_of_prefix_length_le hcv huv ?_
    rw [hul]
    have e1 := Nat.div_add_mod v.length ℓ
    have e2 := Nat.div_add_mod c.length ℓ
    have hcvl := hcv.length_le
    rw [hcl] at e2
    -- `c.length` is a multiple of `ℓ` at most `v.length`
    have : c.length / ℓ ≤ v.length / ℓ := Nat.div_le_div_right hcvl
    have : ℓ * (c.length / ℓ) ≤ ℓ * (v.length / ℓ) := Nat.mul_le_mul_left _ this
    omega
  obtain ⟨s, hs⟩ := hcu
  obtain ⟨U, hU, -, -⟩ := gpA_desc ℓ M hℓ1 hnd s hc hx (by rw [hs]; exact huv.trans hvx)
  rw [hs] at hU
  have hulm : u.length % ℓ = 0 := by
    rw [hul]
    have e1 := Nat.div_add_mod v.length ℓ
    have : v.length - r = ℓ * (v.length / ℓ) := by omega
    rw [this, Nat.mul_mod_right]
  have hv0 : (usub T v).isSome := by
    simp only [gpA] at hV; rcases h' : usub T v with _ | t
    · rw [h'] at hV; simp at hV
    · rfl
  have hu0 : u ≠ [] := by
    rw [← hs]; intro h
    obtain ⟨tc, htc, -⟩ := gpA_usub ℓ M hc
    simp only [List.append_eq_nil_iff] at h; exact ne_nil_of_usub htc h.1
  by_contra hne
  have hr2 : r + 2 ≤ ℓ := by
    have : (v.length + 1) % ℓ ≠ 0 := hne
    rcases mod_succ_cases ℓ hℓ1 v.length with ⟨e, h⟩ | ⟨e, h⟩
    · omega
    · exact absurd e this
  -- `u` is not a leaf, so it is green
  obtain ⟨a, l, c', r', hun'⟩ : ∃ a l c r, usub T u = some (.node a l c r) := by
    by_cases huv' : u = v
    · rw [huv'] at hU ⊢
      obtain ⟨t, ht⟩ := Option.isSome_iff_exists.mp hv0
      rcases t with y | ⟨a, l, c, r⟩
      · simp [gpA, ht, gp, hun] at hV
      · exact ⟨a, l, c, r, ht⟩
    · exact usub_node_of_below huv huv' hu0 hv0
  have hgr := (gpA_green ℓ M hℓ1 hU hulm hun').1
  have hvs : v = u ++ v.drop u.length := (List.take_append_drop _ v).symm.trans (by
    rw [hu]; congr 1; rw [hul])
  have hdl : (v.drop u.length).length = r := by
    rw [List.length_drop, hul]; have := Nat.mod_le v.length ℓ; omega
  rw [hvs] at hV
  exact not_unary ℓ M (by omega) hU hulm hgr (by rw [hdl]; exact hr2) hV w V' hun

/- The comb of the pruned subtrees of the children of a vertex that is not a leaf. -/
theorem gpA_comb (hℓ : 1 ≤ ℓ) {T : UTree X} {v : List Bool} {V : RTreeU X}
    (h : gpA ℓ M T v = some V) {a c : ℝ} {l r : RTree X} (ht : usub T v = some (.node a l c r)) :
    comb a (gpA ℓ M T (v ++ [false])) c (gpA ℓ M T (v ++ [true])) = some V := by
  rw [gpA_node (M := M) hℓ ht] at h
  split_ifs at h
  · exact (Option.filter_eq_some_iff.mp h).1
  · exact h

/- **A binary pruned subtree has leaves below both children of its vertex.** -/
theorem node_children (hℓ : 1 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {v : List Bool}
    {a c : ℝ} {V0 V1 : RTreeU X} (h : gpA ℓ M T v = some (.node a V0 c V1)) (b : Bool) :
    ∃ x ∈ (RTreeU.node a V0 c V1).labels, v ++ [b] <+: uaddr T x := by
  obtain ⟨t, ht, hg⟩ := gpA_usub ℓ M h
  rcases t with y | ⟨a', l, c', r⟩
  · simp [gp] at hg
  · have hcomb := gpA_comb ℓ M hℓ h ht
    rcases h0 : gpA ℓ M T (v ++ [false]) with _ | W0 <;>
      rcases h1 : gpA ℓ M T (v ++ [true]) with _ | W1 <;> rw [h0, h1] at hcomb <;>
      simp only [comb, Option.some.injEq, reduceCtorEq, RTreeU.node.injEq] at hcomb
    obtain ⟨-, rfl, -, rfl⟩ := hcomb
    cases b
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' W0)
      exact ⟨x, by simp [RTreeU.labels_node, hx], (gpA_labels_below ℓ M hnd h0 hx).2⟩
    · obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' W1)
      exact ⟨x, by simp [RTreeU.labels_node, hx], (gpA_labels_below ℓ M hnd h1 hx).2⟩

/- A pruned subtree that is a leaf is at a leaf. -/
theorem gpA_leaf {T : UTree X} (hnd : T.labels.Nodup) {v : List Bool} {z : X}
    (h : gpA ℓ M T v = some (.leaf z)) : uaddr T z = v := by
  obtain ⟨t, ht, hg⟩ := gpA_usub ℓ M h
  rcases t with y | ⟨a, l, c, r⟩
  · simp only [gp, Option.some.injEq, RTreeU.leaf.injEq] at hg; subst hg
    have hxb : y ∈ ubelow T v := by rw [ubelow_of_usub ht]; simp [rtreeLeafset, RTree.leaves]
    have hxl : y ∈ T.labels := by
      have := ubelow_subset_labels T _ hxb; simpa [labelSet] using this
    exact eq_of_leaf_prefix ht ((mem_ubelow_iff hnd hxl (ne_nil_of_usub ht)).mp hxb)
      (by rw [usub_uaddr hxl]; rfl)
  · simp only [gp] at hg
    split_ifs at hg
    · have := (Option.filter_eq_some_iff.mp hg).1
      revert this
      rcases gp ℓ M (nextR ℓ (offs ℓ v.length)) l with _ | p <;>
        rcases gp ℓ M (nextR ℓ (offs ℓ v.length)) r with _ | q <;> simp [comb]
    · revert hg
      rcases gp ℓ M (nextR ℓ (offs ℓ v.length)) l with _ | p <;>
        rcases gp ℓ M (nextR ℓ (offs ℓ v.length)) r with _ | q <;> simp [comb]

/- **A vertex of shape on the way to a leaf**, at least `K + 1` levels below the cluster root
`c` (or at the leaf) and at most `K + 2`: a leaf or a vertex whose pruned subtree has leaves
below both children. -/
theorem deep_shape (hℓ : 3 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {c : List Bool}
    {C : RTreeU X} (hc : gpA ℓ M T c = some C) (hcl : c.length % ℓ = 0)
    (hcb : ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T x) {z : X} (hz : z ∈ C.labels) (K : ℕ) :
    ∃ y Y, c <+: y ∧ c ≠ y ∧ gpA ℓ M T y = some Y ∧ z ∈ Y.labels ∧
      (∀ x ∈ Y.labels, x ∈ C.labels) ∧ y.length ≤ c.length + K + 2 ∧
      (c.length + K + 1 ≤ y.length ∨ y = uaddr T z) ∧
      ((Y = .leaf z ∧ y = uaddr T z) ∨ ∀ b, ∃ x ∈ Y.labels, y ++ [b] <+: uaddr T x) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  have hcA : c <+: uaddr T z := (gpA_labels_below ℓ M hnd hc hz).2
  have hzl : z ∈ T.labels := (gpA_labels_below ℓ M hnd hc hz).1
  have hA := usub_uaddr hzl (T := T)
  have hcA' : c ≠ uaddr T z := by
    intro h
    obtain ⟨x, hx, hcx⟩ := hcb false
    obtain ⟨s, hs⟩ := hcx
    have hxl := (gpA_labels_below ℓ M hnd hc hx).1
    have h1 := usub_uaddr hxl (T := T)
    rw [← hs, List.append_assoc, h, usub_leaf_append hA (by simp)] at h1
    simp at h1
  -- descend in the cluster along the way to `z`
  have desc : ∀ n, c.length ≤ n → ∃ v V, v = (uaddr T z).take n ∧ c <+: v ∧
      gpA ℓ M T v = some V ∧ z ∈ V.labels ∧ ∀ x ∈ V.labels, x ∈ C.labels := by
    intro n hn
    have hcl' := hcA.length_le
    have hcv : c <+: (uaddr T z).take n := List.prefix_of_prefix_length_le hcA
      (List.take_prefix _ _) (by simp; omega)
    obtain ⟨V, hV, hzV, hsub⟩ := gpA_desc ℓ M hℓ1 hnd (((uaddr T z).take n).drop c.length) hc hz
      (by rw [List.prefix_iff_eq_append.mp hcv]; exact List.take_prefix _ _)
    rw [List.prefix_iff_eq_append.mp hcv] at hV
    exact ⟨_, V, rfl, hcv, hV, hzV, hsub⟩
  by_cases hlen : (uaddr T z).length ≤ c.length + K + 1
  · refine ⟨uaddr T z, .leaf z, hcA, hcA', by simp [gpA, hA, gp],
      by simp [RTreeU.labels, RTreeU.leaves], fun x hx => ?_, by omega, Or.inr rfl,
      Or.inl ⟨rfl, rfl⟩⟩
    simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx; rw [hx]; exact hz
  push Not at hlen
  obtain ⟨v, V, rfl, hcv, hV, hzV, hsub⟩ := desc (c.length + K + 1) (by omega)
  have hvl : ((uaddr T z).take (c.length + K + 1)).length = c.length + K + 1 := by
    simp; omega
  have hvA : (uaddr T z).take (c.length + K + 1) <+: uaddr T z := List.take_prefix _ _
  rcases V with z' | ⟨w, V''⟩ | ⟨a, V0, b, V1⟩
  · exfalso
    have e := gpA_leaf ℓ M hnd hV
    have h1 := usub_uaddr (gpA_labels_below ℓ M hnd hV (x := z') (by simp [RTreeU.labels,
      RTreeU.leaves])).1 (T := T)
    rw [e] at h1
    have := congrArg List.length (eq_of_leaf_prefix h1 hvA (by rw [hA]; rfl))
    rw [hvl] at this; omega
  · -- a unary vertex: its child is on an `ℓ`-level
    have hu := unary_level ℓ M hℓ hnd hc hcl hcv hz hvA hV rfl
    obtain ⟨v', V', rfl, hcv', hV', hzV', hsub'⟩ := desc (c.length + K + 2) (by omega)
    have hvl' : ((uaddr T z).take (c.length + K + 2)).length = c.length + K + 2 := by
      simp; omega
    have hvA' : (uaddr T z).take (c.length + K + 2) <+: uaddr T z := List.take_prefix _ _
    rcases V' with z'' | ⟨w', V3⟩ | ⟨a, V0, b, V1⟩
    · have e := gpA_leaf ℓ M hnd hV'
      have hz'' := (gpA_labels_below ℓ M hnd hV' (x := z'')
        (by simp [RTreeU.labels, RTreeU.leaves])).1
      have h1 := usub_uaddr hz'' (T := T)
      rw [e] at h1
      have e2 := eq_of_leaf_prefix h1 hvA' (by rw [hA]; rfl)
      have e3 : z'' = z := uaddr_inj hz'' hzl (e.trans e2.symm)
      subst e3
      refine ⟨_, _, hcv', fun h => absurd (congrArg List.length h) (by omega),
        hV', hzV', hsub', by omega, Or.inl (by omega),
        Or.inl ⟨rfl, e2.symm⟩⟩
    · exfalso
      have hu' := unary_level ℓ M hℓ hnd hc hcl hcv' hz hvA' hV' rfl
      rw [hvl'] at hu'; rw [hvl] at hu
      have e : c.length + K + 2 + 1 = (c.length + K + 1 + 1) + 1 := by ring
      rw [e, Nat.add_mod, hu, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)] at hu'
      exact absurd hu' one_ne_zero
    · refine ⟨_, _, hcv', fun h => absurd (congrArg List.length h) (by omega),
        hV', hzV', hsub', by omega, Or.inl (by omega),
        Or.inr (node_children ℓ M hℓ1 hnd hV')⟩
  · refine ⟨_, _, hcv, fun h => absurd (congrArg List.length h) (by omega),
      hV, hzV, hsub, by omega, Or.inl (by omega),
      Or.inr (node_children ℓ M hℓ1 hnd hV)⟩

omit hpos₀ hpos₁ hL₀ hL₁ in
/- **A shaped vertex strictly below a branching cluster root is a candidate**, with an image
of the same shape. -/
theorem cand_of_shape {c : List Bool} {C : RTreeU X}
    (hcb : ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T₀ x) {y : List Bool} {Y : RTreeU X}
    (hcy : c <+: y) (hne : c ≠ y) (hYC : ∀ x ∈ Y.labels, x ∈ C.labels) {z : X}
    (hsh : (Y = .leaf z ∧ y = uaddr T₀ z) ∨ ∀ b, ∃ x ∈ Y.labels, y ++ [b] <+: uaddr T₀ x)
    (hz : z ∈ Y.labels) :
    ∃ y₁, Cand T₀ T₁ C.labels.toFinset y y₁ ∧ Shape T₀ T₁ C.labels.toFinset Y y y₁ := by
  rcases hsh with ⟨rfl, rfl⟩ | hb
  · have hzC : z ∈ C.labels.toFinset := List.mem_toFinset.mpr (hYC z hz)
    exact ⟨uaddr T₁ z, Or.inl ⟨z, hzC, rfl, rfl⟩, Or.inl ⟨z, hzC, rfl, rfl, rfl⟩⟩
  · -- a leaf of the cluster outside the subtree of `y`
    obtain ⟨s, rfl⟩ := hcy
    rcases s with _ | ⟨b₀, s⟩
    · exact absurd (by simp) hne
    obtain ⟨w, hw, hcw⟩ := hcb (!b₀)
    have hwy : ¬c ++ b₀ :: s <+: uaddr T₀ w := by
      intro h
      have k : c ++ [b₀] <+: c ++ b₀ :: s := ⟨s, by simp⟩
      have := prefix_singleton_eq (k.trans h) hcw
      cases b₀ <;> simp at this
    obtain ⟨a1, ha1, h1⟩ := hb false
    obtain ⟨a2, ha2, h2⟩ := hb true
    have m : ∀ x ∈ Y.labels, x ∈ C.labels.toFinset := fun x hx => List.mem_toFinset.mpr (hYC x hx)
    exact ⟨_, Or.inr ⟨a1, m a1 ha1, a2, m a2 ha2, w, List.mem_toFinset.mpr hw, h1, h2, hwy, rfl⟩,
      Or.inr ⟨hb, w, List.mem_toFinset.mpr hw, hwy⟩⟩

/- **The children of a branching green `ℓ`-vertex are leaves or branch in its cluster.** -/
theorem child_shape (hℓ : 3 ≤ ℓ) {T : UTree X} (hnd : T.labels.Nodup) {c : List Bool}
    {C : RTreeU X} (hc : gpA ℓ M T c = some C) (hcl : c.length % ℓ = 0)
    (hcb : ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T x) (b : Bool) :
    ∃ Y, gpA ℓ M T (c ++ [b]) = some Y ∧ (∀ x ∈ Y.labels, x ∈ C.labels) ∧
      ∃ z ∈ Y.labels, (Y = .leaf z ∧ c ++ [b] = uaddr T z) ∨
        ∀ b', ∃ x ∈ Y.labels, c ++ [b] ++ [b'] <+: uaddr T x := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨x, hx, hcx⟩ := hcb b
  obtain ⟨Y, hY, hxY, hsub⟩ := gpA_desc ℓ M hℓ1 hnd [b] hc hx hcx
  refine ⟨Y, hY, hsub, ?_⟩
  -- `c` is green, so `Y` is not unary
  obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hc
  rcases t with y | ⟨a, l, c', r⟩
  · exfalso
    have h1 := usub_uaddr (gpA_labels_below ℓ M hnd hc hx).1 (T := T)
    obtain ⟨s, hs⟩ := hcx
    rw [← hs, List.append_assoc, usub_leaf_append ht (by simp)] at h1; simp at h1
  have hg := (gpA_green ℓ M hℓ1 hc hcl ht).1
  rcases Y with z | ⟨w, V'⟩ | ⟨a', Y0, b', Y1⟩
  · exact ⟨z, by simp [RTreeU.labels, RTreeU.leaves], Or.inl ⟨rfl, (gpA_leaf ℓ M hnd hY).symm⟩⟩
  · exact absurd rfl (not_unary ℓ M (by omega) hc hcl hg (s := [b]) (by simp; omega) hY w V')
  · obtain ⟨z, hz⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' (RTreeU.node a' Y0 b' Y1))
    exact ⟨z, hz, Or.inr (node_children ℓ M hℓ1 hnd hY)⟩

/- A vertex below a vertex of the address tree is at least as many edges away as the difference
of depths. -/
theorem mem_pathE_child (c : List Bool) (b : Bool) (hc : c ≠ []) :
    c ++ [b] ∈ pathE c (c ++ [b]) := by
  have n1 : c ++ [b] ≠ [false] := by
    rcases c with _ | ⟨a, c⟩
    · exact absurd rfl hc
    · simp
  have h1 : c ++ [b] ∈ ancE (c ++ [b]) :=
    (mem_ancE_iff (by simp)).mpr ⟨List.prefix_refl _, by simp, n1⟩
  have h2 : c ++ [b] ∉ ancE c := fun h => by
    have := ((mem_ancE_iff hc).mp h).1.length_le; simp at this
  exact Finset.mem_symmDiff.mpr (Or.inr ⟨h1, h2⟩)

theorem gdist_child (c : List Bool) (b : Bool) : gdist c (c ++ [b]) ≤ 1 := by
  rw [card_pathE]
  have h1 : ancE c \ ancE (c ++ [b]) = ∅ := by
    rw [Finset.sdiff_eq_empty_iff_subset]
    exact ancE_subset_of_prefix' (List.prefix_append c [b])
  have h2 : ancE (c ++ [b]) \ ancE c ⊆ {c ++ [b]} := by
    intro e he
    rw [Finset.mem_sdiff] at he
    have hcb : c ++ [b] ≠ [] := by simp
    obtain ⟨hp, n0, n1⟩ := (mem_ancE_iff hcb).mp he.1
    rw [Finset.mem_singleton]
    by_contra hne
    have hl : e.length ≤ c.length := by
      have := hp.length_le; simp at this
      rcases Nat.lt_or_ge e.length (c.length + 1) with h | h
      · omega
      · exact absurd (hp.eq_of_length (by simp; omega)) hne
    have hec : e <+: c := List.prefix_of_prefix_length_le hp (List.prefix_append c [b]) hl
    have hc0 : c ≠ [] := by rintro rfl; exact n0 (List.prefix_nil.mp hec)
    exact he.2 ((mem_ancE_iff hc0).mpr ⟨hec, n0, n1⟩)
  rw [h1, Finset.card_empty, zero_add]
  exact (Finset.card_le_card h2).trans (by simp)

theorem gdist_prefix {c w : List Bool} (hc : c ≠ []) (hcw : c <+: w) :
    w.length - c.length ≤ gdist c w := by
  rw [card_pathE]
  have : ((Finset.range (w.length - c.length)).image fun k => w.take (c.length + 1 + k)) ⊆
      ancE w \ ancE c := by
    intro e he
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp he
    rw [Finset.mem_range] at hk
    have hw0 : w ≠ [] := by rintro rfl; exact hc (List.prefix_nil.mp hcw)
    have hl : (w.take (c.length + 1 + k)).length = c.length + 1 + k := by
      rw [List.length_take]; omega
    have hc1 := List.length_pos_of_ne_nil hc
    rw [Finset.mem_sdiff]
    have n0 : w.take (c.length + 1 + k) ≠ [] := by
      intro h; rw [h] at hl; simp at hl; omega
    have n1 : w.take (c.length + 1 + k) ≠ [false] := by
      intro h; rw [h] at hl; simp at hl; omega
    refine ⟨(mem_ancE_iff hw0).mpr ⟨List.take_prefix _ _, n0, n1⟩, fun h => ?_⟩
    have := ((mem_ancE_iff hc).mp h).1.length_le
    omega
  have hinj : Set.InjOn (fun k => w.take (c.length + 1 + k))
      (Finset.range (w.length - c.length)) := by
    intro k hk k' hk' h
    simp only [Finset.coe_range, Set.mem_Iio] at hk hk'
    have := congrArg List.length h
    simp only [List.length_take] at this; omega
  have := Finset.card_le_card this
  rw [Finset.card_image_of_injOn hinj, Finset.card_range] at this
  omega

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Goodness passes to candidates below.** -/
theorem good₁_mono {S SZ : Finset X}
    (hM : ∀ y ∈ S, ∀ z ∈ S, edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    {q q₁ w w₁ : List Bool} (hq : Cand T₀ T₁ S q q₁) (hw : Cand T₀ T₁ S w w₁) (hqw : q <+: w)
    (hout : ∃ a ∈ S, ¬q <+: uaddr T₀ a) (g : Good₁ T₀ T₁ S SZ q q₁) :
    Good₁ T₀ T₁ S SZ w w₁ := by
  obtain ⟨a', ha', hqa'⟩ := hout
  intro b hb hwb a ha
  have k1 := (hq.dist_below hpos₀ hpos₁ hL₀ hL₁ hM hw hqw hb hwb ha' hqa').1
  exact btw_trans k1 (g b hb (hqw.trans hwb) a ha)

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A good first vertex of a cluster**: the cluster root if it is a leaf, otherwise a child of
it that is good toward the other leaf set. -/
theorem good_first (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) {SZ : Finset X} {c : List Bool}
    {C : RTreeU X} (hc : gpA ℓ M T₀ c = some C)
    (hM : ∀ y ∈ C.labels.toFinset, ∀ z ∈ C.labels.toFinset,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₁ : SplitDisj (C.labels.toFinset.image (uaddr T₁)) (SZ.image (uaddr T₁)))
    (hsh : (∃ z, C = .leaf z) ∨
      (c.length % ℓ = 0 ∧ ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T₀ x)) :
    ∃ p p₁ P, gpA ℓ M T₀ p = some P ∧ (∀ x ∈ P.labels, x ∈ C.labels) ∧
      Cand T₀ T₁ C.labels.toFinset p p₁ ∧ Shape T₀ T₁ C.labels.toFinset P p p₁ ∧
      Good₁ T₀ T₁ C.labels.toFinset SZ p p₁ ∧
      ((p = c ∧ ∃ z, C = .leaf z) ∨ ∃ b, p = c ++ [b] ∧ c.length % ℓ = 0 ∧
        ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T₀ x) := by
  rcases hsh with ⟨z, rfl⟩ | ⟨hcl, hcb⟩
  · have e := gpA_leaf ℓ M hnd₀ hc
    have hzC : z ∈ (RTreeU.leaf z : RTreeU X).labels.toFinset := by
      simp [RTreeU.labels, RTreeU.leaves]
    refine ⟨c, uaddr T₁ z, .leaf z, hc, fun _ h => h, Or.inl ⟨z, hzC, e.symm, rfl⟩,
      Or.inl ⟨z, hzC, e.symm, rfl, rfl⟩, ?_, Or.inl ⟨rfl, z, rfl⟩⟩
    rw [← e]; exact (leaf_good (T₁ := T₁) (S := (RTreeU.leaf z).labels.toFinset) (SZ := SZ) hL₀).2.1
  · -- both children are candidates; one of them is good
    have hch : ∀ b, ∃ y₁ Y, gpA ℓ M T₀ (c ++ [b]) = some Y ∧ (∀ x ∈ Y.labels, x ∈ C.labels) ∧
        Cand T₀ T₁ C.labels.toFinset (c ++ [b]) y₁ ∧
          Shape T₀ T₁ C.labels.toFinset Y (c ++ [b]) y₁ := by
      intro b
      obtain ⟨Y, hY, hYC, z, hz, hsh⟩ := child_shape ℓ M hℓ hnd₀ hc hcl hcb b
      obtain ⟨y₁, hcy, hshy⟩ := cand_of_shape (T₁ := T₁) hcb (List.prefix_append c [b])
        (by simp) hYC (hsh.imp (fun h => ⟨h.1, h.2⟩) id) hz
      exact ⟨y₁, Y, hY, hYC, hcy, hshy⟩
    obtain ⟨y0, Y0, hY0, hY0C, hc0, hs0⟩ := hch false
    obtain ⟨y1, Y1, hY1, hY1C, hc1, hs1⟩ := hch true
    have hinc : Incomp (c ++ [false]) (c ++ [true]) := by
      simpa using incomp_children (w := c) (s := []) (s' := [])
    by_cases g0 : Good₁ T₀ T₁ C.labels.toFinset SZ (c ++ [false]) y0
    · exact ⟨_, y0, Y0, hY0, hY0C, hc0, hs0, g0, Or.inr ⟨false, rfl, hcl, hcb⟩⟩
    · by_cases g1 : Good₁ T₀ T₁ C.labels.toFinset SZ (c ++ [true]) y1
      · exact ⟨_, y1, Y1, hY1, hY1C, hc1, hs1, g1, Or.inr ⟨true, rfl, hcl, hcb⟩⟩
      · exact absurd (two_bad₁ hpos₀ hpos₁ hL₀ hL₁ hM hSD₁ hc0 hc1 hinc g0 g1) id

include hpos₀ hpos₁ hL₀ hL₁ in
/- **Deep candidates toward a leaf are good** when the good first vertices `p`, `q` of two
clusters are at equal distances in the two trees: a shaped vertex at least `K₀ + 1` levels below
the cluster root on the way to a leaf, with `K₀ ≥ (g + L) / f`, is good. -/
theorem good_deep (hnd₀ : T₀.labels.Nodup) {f g L : ℝ} (hf : 0 < f)
    (hT₀f : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w) (hT₀g : ∀ w ∈ utreeEdgeLengths T₀, w ≤ g)
    {c c' : List Bool} {C C' : RTreeU X} (hc : gpA ℓ M T₀ c = some C)
    (hc' : gpA ℓ M T₀ c' = some C')
    (hL : edist T₀ c' c ≤ L)
    (hM : ∀ y ∈ C.labels.toFinset, ∀ z ∈ C.labels.toFinset,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₁ : SplitDisj (C.labels.toFinset.image (uaddr T₁)) (C'.labels.toFinset.image (uaddr T₁)))
    {p p₁ q q₁ : List Bool} {P Q : RTreeU X} (b₀ : Bool) (hpc : p = c ++ [b₀])
    (hP : gpA ℓ M T₀ p = some P) (hPC : ∀ x ∈ P.labels, x ∈ C.labels)
    (hp : Cand T₀ T₁ C.labels.toFinset p p₁) (hshp : Shape T₀ T₁ C.labels.toFinset P p p₁)
    (gp : Good₁ T₀ T₁ C.labels.toFinset C'.labels.toFinset p p₁)
    (hQ : gpA ℓ M T₀ q = some Q) (hQC : ∀ x ∈ Q.labels, x ∈ C'.labels)
    (hq : Cand T₀ T₁ C'.labels.toFinset q q₁)
    (gq : Good₁ T₀ T₁ C'.labels.toFinset C.labels.toFinset q q₁) (hqc : edist T₀ q c' ≤ g)
    (hG0 : edist T₀ p q = edist T₁ p₁ q₁) {K₀ : ℕ} (hK₀ : (g + L) / f < K₀ + 1)
    {w w₁ : List Bool} (hw : Cand T₀ T₁ C.labels.toFinset w w₁) (hcw : c <+: w)
    (hwd : c.length + K₀ + 1 ≤ w.length) :
    Good₁ T₀ T₁ C.labels.toFinset C'.labels.toFinset w w₁ := by
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  -- below the good `p`, goodness passes down
  by_cases hpw : p <+: w
  · rcases hshp with ⟨x, hx, rfl, rfl, rfl⟩ | ⟨-, a', ha', hpa'⟩
    · -- `p` is a leaf, so `w = p`
      have hw' : w = uaddr T₀ x := eq_of_leaf_prefix (usub_uaddr (hL₀ x)) hpw
        (hw.valid hL₀ hL₁).1
      rcases hw with ⟨x', hx', hwx, rfl⟩ | ⟨a1, -, -, -, -, -, h1, -, -, -⟩
      · rw [hwx]
        exact (leaf_good (T₁ := T₁) (S := C.labels.toFinset) (SZ := C'.labels.toFinset) hL₀).2.1
      · exfalso
        rw [hw'] at h1
        have := (usub_leaf_append (usub_uaddr (hL₀ x)) (s := [false]) (by simp))
        have h2 := usub_isSome_of_prefix h1 (by simp) (by rw [usub_uaddr (hL₀ a1)]; rfl)
        rw [this] at h2; simp at h2
    · exact good₁_mono hpos₀ hpos₁ hL₀ hL₁ hM hp hw hpw ⟨a', ha', hpa'⟩ gp
  by_contra bad
  -- `w` is in the other child subtree of `c`
  have hinc : Incomp w p := by
    refine ⟨fun h => ?_, hpw⟩
    have hl := h.length_le; rw [hpc] at hl; simp at hl
    have e : w = p := h.eq_of_length (by rw [hpc]; simp; omega)
    exact hpw (e ▸ List.prefix_refl _)
  obtain ⟨x, hxP, hpx⟩ : ∃ x ∈ P.labels, p <+: uaddr T₀ x := by
    obtain ⟨x, hx⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' P)
    exact ⟨x, hx, (gpA_labels_below ℓ M hnd₀ hP hx).2⟩
  obtain ⟨y, hyQ, hqy⟩ : ∃ y ∈ Q.labels, q <+: uaddr T₀ y := by
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Q)
    exact ⟨y, hy, (gpA_labels_below ℓ M hnd₀ hQ hy).2⟩
  have hb := bad_shallow hpos₀ hpos₁ hL₀ hL₁ hM hSD₁ hq hp hw gq gp
    (by rw [edist_comm, hG0, edist_comm]) bad hinc (List.mem_toFinset.mpr (hQC y hyQ)) hqy
    (List.mem_toFinset.mpr (hPC x hxP)) hpx
  -- distances in `T⁰`
  obtain ⟨tc, htc, -⟩ := gpA_usub ℓ M hc
  obtain ⟨tc', htc', -⟩ := gpA_usub ℓ M hc'
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).1
  obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.mp (hq.valid hL₀ hL₁).1
  obtain ⟨tw, htw⟩ := Option.isSome_iff_exists.mp (hw.valid hL₀ hL₁).1
  have ux := usub_uaddr (hL₀ x) (T := T₀)
  have hcw' : c ++ [!b₀] <+: w := by
    obtain ⟨s, rfl⟩ := hcw
    rcases s with _ | ⟨b, s⟩
    · simp at hwd
    · have : b = !b₀ := by
        cases b <;> cases b₀ <;> simp_all [Incomp]
      subst this; exact ⟨s, by simp⟩
  have hcx : ¬c ++ [!b₀] <+: uaddr T₀ x := by
    intro h; rw [hpc] at hpx
    have := prefix_singleton_eq h hpx; cases b₀ <;> simp at this
  have e1 := edist_btw htw htc ux (btw_child hcw' hcx)
  have e2 := edist_btw ux htp htc (btw_below hpx (fun h => by
    have := h.length_le; rw [hpc] at this; simp at this))
  have e3 := edist_le4 hT₀ htq htc' htc htp
  have hcp : edist T₀ c p ≤ g := by
    have h1 := edist_le hT₀g htc htp
    have hg : (gdist c p : ℝ) ≤ 1 := by rw [hpc]; exact_mod_cast gdist_child c b₀
    have hg0 : 0 ≤ g := le_trans (hT₀ _ (uw_mem (List.mem_toFinset.mp
      (pathE_subset_uaddrs htc htp
          (by rw [hpc]; exact mem_pathE_child c b₀ (ne_nil_of_usub htc))))))
      (hT₀g _ (uw_mem (List.mem_toFinset.mp
      (pathE_subset_uaddrs htc htp
          (by rw [hpc]; exact mem_pathE_child c b₀ (ne_nil_of_usub htc))))))
    nlinarith
  have hcw2 := edist_ge hT₀f htc htw
  have hgd := gdist_prefix (ne_nil_of_usub htc) hcw
  have hgd' : ((w.length - c.length : ℕ) : ℝ) ≤ gdist c w := by exact_mod_cast hgd
  have hK : (K₀ + 1 : ℝ) ≤ ((w.length - c.length : ℕ) : ℝ) := by
    have : K₀ + 1 ≤ w.length - c.length := by omega
    exact_mod_cast this
  have hfK : g + L < f * (K₀ + 1) := by rw [div_lt_iff₀ hf] at hK₀; linarith
  rw [edist_comm T₀ (uaddr T₀ x) c] at e2
  have c1 := edist_comm T₀ c w
  have c2 := edist_comm T₀ p (uaddr T₀ x)
  have c3 := edist_comm T₀ p c
  have c4 := edist_comm T₀ q p
  have hm := mul_le_mul_of_nonneg_left (hK.trans hgd') hf.le
  linarith

omit hpos₀ hpos₁ in
include hL₀ in
/- The image of a leaf candidate is the leaf. -/
theorem cand_leaf {S : Finset X} {z : X} {y₁ : List Bool} (h : Cand T₀ T₁ S (uaddr T₀ z) y₁) :
    y₁ = uaddr T₁ z := by
  rcases h with ⟨x, -, hx, rfl⟩ | ⟨a1, -, -, -, -, -, h1, -, -, -⟩
  · rw [uaddr_inj (hL₀ x) (hL₀ z) hx.symm]
  · exfalso
    have h2 := usub_isSome_of_prefix h1 (by simp) (by rw [usub_uaddr (hL₀ a1)]; rfl)
    rw [usub_leaf_append (usub_uaddr (hL₀ z)) (by simp)] at h2; simp at h2

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A good shaped vertex on the way to a leaf**, within `K₀ + 2` levels below the cluster root,
when the good first vertices `p`, `q` are at equal distances in the two trees. -/
theorem deep_good_vertex (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) {f g L : ℝ} (hf : 0 < f)
    (hT₀f : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w) (hT₀g : ∀ w ∈ utreeEdgeLengths T₀, w ≤ g)
    {c c' : List Bool} {C C' : RTreeU X} (hc : gpA ℓ M T₀ c = some C)
    (hc' : gpA ℓ M T₀ c' = some C') (hL : edist T₀ c' c ≤ L)
    (hM : ∀ y ∈ C.labels.toFinset, ∀ z ∈ C.labels.toFinset,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₁ : SplitDisj (C.labels.toFinset.image (uaddr T₁)) (C'.labels.toFinset.image (uaddr T₁)))
    {p p₁ q q₁ : List Bool} {P Q : RTreeU X} (hP : gpA ℓ M T₀ p = some P)
    (hPC : ∀ x ∈ P.labels, x ∈ C.labels) (hp : Cand T₀ T₁ C.labels.toFinset p p₁)
    (hshp : Shape T₀ T₁ C.labels.toFinset P p p₁)
    (gp : Good₁ T₀ T₁ C.labels.toFinset C'.labels.toFinset p p₁)
    (hpw : (p = c ∧ ∃ z, C = .leaf z) ∨
      ∃ b, p = c ++ [b] ∧ c.length % ℓ = 0 ∧ ∀ b, ∃ x ∈ C.labels, c ++ [b] <+: uaddr T₀ x)
    (hQ : gpA ℓ M T₀ q = some Q) (hQC : ∀ x ∈ Q.labels, x ∈ C'.labels)
    (hq : Cand T₀ T₁ C'.labels.toFinset q q₁)
    (gq : Good₁ T₀ T₁ C'.labels.toFinset C.labels.toFinset q q₁) (hqc : edist T₀ q c' ≤ g)
    (hG0 : edist T₀ p q = edist T₁ p₁ q₁) {K₀ : ℕ} (hK₀ : (g + L) / f < K₀ + 1) {z : X}
    (hz : z ∈ C.labels) :
    ∃ y y₁ Y, gpA ℓ M T₀ y = some Y ∧ (∀ x ∈ Y.labels, x ∈ C.labels) ∧ y <+: uaddr T₀ z ∧
      Cand T₀ T₁ C.labels.toFinset y y₁ ∧ Shape T₀ T₁ C.labels.toFinset Y y y₁ ∧
      Good₁ T₀ T₁ C.labels.toFinset C'.labels.toFinset y y₁ ∧
      ∃ s, y = c ++ s ∧ s.length ≤ K₀ + 2 := by
  rcases hpw with ⟨rfl, z₀, rfl⟩ | ⟨b₀, hpc, hcl, hcb⟩
  · rw [hc] at hP; cases hP
    have hz0 : z = z₀ := by simpa [RTreeU.labels, RTreeU.leaves] using hz
    subst hz0
    exact ⟨p, p₁, .leaf z, hc, hPC, (gpA_leaf ℓ M hnd₀ hc).symm ▸ List.prefix_refl _, hp, hshp, gp,
      [], by simp, by simp⟩
  · obtain ⟨y, Y, hcy, hne, hY, hzY, hYC, hyl, hdeep, hsh⟩ :=
      deep_shape ℓ M hℓ hnd₀ hc hcl hcb hz K₀
    obtain ⟨y₁, hcy₁, hshy⟩ := cand_of_shape (T₁ := T₁) hcb hcy hne hYC hsh hzY
    have hyz : y <+: uaddr T₀ z := (gpA_labels_below ℓ M hnd₀ hY hzY).2
    obtain ⟨s, hs⟩ := hcy
    refine ⟨y, y₁, Y, hY, hYC, hyz, hcy₁, hshy, ?_, s, hs.symm, by
      have := congrArg List.length hs; simp at this; omega⟩
    rcases hdeep with hd | hd
    · exact good_deep ℓ M hpos₀ hpos₁ hL₀ hL₁ hnd₀ hf hT₀f hT₀g hc hc' hL hM hSD₁ b₀ hpc
        hP hPC hp hshp gp hQ hQC hq gq hqc hG0 hK₀ hcy₁ ⟨s, hs⟩ hd
    · subst hd
      rw [cand_leaf hL₀ hcy₁]
      exact (leaf_good (T₁ := T₁) (S := C.labels.toFinset) (SZ := C'.labels.toFinset) hL₀).2.1

include hpos₀ hpos₁ hL₀ hL₁ in
/- **A raw panel from a mismatch between two clusters** (in the many-R case of the source's proof
of Proposition 3, §5.5, by a route derived here). Two leaves of two clusters with split-disjoint
leaf sets, at different distances in the two trees, give a raw panel within `K₀ + 2ℓ + 3` levels
below the cluster roots, for `K₀ + 1 > (g + L) / f` with `L` the distance of the cluster
roots. -/
theorem panel_of_mismatch (hℓ : 3 ≤ ℓ) (hnd₀ : T₀.labels.Nodup) (hnd₁ : T₁.labels.Nodup)
    {f g L : ℝ} (hf : 0 < f) (hg0 : 0 ≤ g) (hT₀f : ∀ w ∈ utreeEdgeLengths T₀, f ≤ w)
    (hT₀g : ∀ w ∈ utreeEdgeLengths T₀, w ≤ g) {ca cb : List Bool} {Ca Cb : RTreeU X}
    (hca : gpA ℓ M T₀ ca = some Ca) (hcb : gpA ℓ M T₀ cb = some Cb)
    (hshA : (∃ z, Ca = .leaf z) ∨
      (ca.length % ℓ = 0 ∧ ∀ b, ∃ x ∈ Ca.labels, ca ++ [b] <+: uaddr T₀ x))
    (hshB : (∃ z, Cb = .leaf z) ∨
      (cb.length % ℓ = 0 ∧ ∀ b, ∃ x ∈ Cb.labels, cb ++ [b] <+: uaddr T₀ x))
    (hMa : ∀ y ∈ Ca.labels.toFinset, ∀ z ∈ Ca.labels.toFinset,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hMb : ∀ y ∈ Cb.labels.toFinset, ∀ z ∈ Cb.labels.toFinset,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hSD₀ : SplitDisj (Ca.labels.toFinset.image (uaddr T₀)) (Cb.labels.toFinset.image (uaddr T₀)))
    (hSD₁ : SplitDisj (Ca.labels.toFinset.image (uaddr T₁)) (Cb.labels.toFinset.image (uaddr T₁)))
    (hinc : Incomp ca cb) (hL : edist T₀ ca cb ≤ L) {a b : X} (ha : a ∈ Ca.labels)
    (hb : b ∈ Cb.labels)
    (hab : edist T₀ (uaddr T₀ a) (uaddr T₀ b) ≠ edist T₁ (uaddr T₁ a) (uaddr T₁ b))
    {K₀ : ℕ} (hK₀ : (g + L) / f < K₀ + 1) :
    ∃ R : RawPanel ℓ M T₀ T₁, 0 < |edist T₀ R.y₀ R.z₀ - edist T₁ R.y₁ R.z₁| ∧
      (∃ s, R.y₀ = ca ++ s ∧ s.length ≤ K₀ + 2 * ℓ + 3) ∧
      (∃ s, R.z₀ = cb ++ s ∧ s.length ≤ K₀ + 2 * ℓ + 3) ∧
      PanelIn ℓ M R Ca.labels.toFinset Cb.labels.toFinset := by
  have hT₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 ≤ w := fun w hw => (hpos₀ w hw).le
  have hT₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 ≤ w := fun w hw => (hpos₁ w hw).le
  set Sa := Ca.labels.toFinset
  set Sb := Cb.labels.toFinset
  have hSD₁' := splitDisj_comm hSD₁
  have hSD₀' := splitDisj_comm hSD₀
  obtain ⟨tca, htca, -⟩ := gpA_usub ℓ M hca
  obtain ⟨tcb, htcb, -⟩ := gpA_usub ℓ M hcb
  -- good first vertices
  obtain ⟨p, p₁, P, hP, hPC, hp, hshp, gp, hpw⟩ :=
    good_first ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hca hMa hSD₁ hshA
  obtain ⟨q, q₁, Q, hQ, hQC, hq, hshq, gq, hqw⟩ :=
    good_first ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hcb hMb hSD₁' hshB
  have hPS : ∀ x ∈ P.labels, x ∈ Sa := fun x hx => List.mem_toFinset.mpr (hPC x hx)
  have hQS : ∀ x ∈ Q.labels, x ∈ Sb := fun x hx => List.mem_toFinset.mpr (hQC x hx)
  have depthP : ∃ s, p = ca ++ s ∧ s.length ≤ 1 := by
    rcases hpw with ⟨rfl, -⟩ | ⟨b, rfl, -, -⟩
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[b], rfl, by simp⟩
  have depthQ : ∃ s, q = cb ++ s ∧ s.length ≤ 1 := by
    rcases hqw with ⟨rfl, -⟩ | ⟨b, rfl, -, -⟩
    · exact ⟨[], by simp, by simp⟩
    · exact ⟨[b], rfl, by simp⟩
  have glue : ∀ {y z : List Bool}, (∃ s, y = ca ++ s ∧ s.length ≤ K₀ + 2) →
      (∃ s, z = cb ++ s ∧ s.length ≤ K₀ + 2) → ∀ R : RawPanel ℓ M T₀ T₁,
      (∃ s, R.y₀ = y ++ s ∧ s.length ≤ 2 * ℓ + 1) → (∃ s, R.z₀ = z ++ s ∧ s.length ≤ 2 * ℓ + 1) →
      (∃ s, R.y₀ = ca ++ s ∧ s.length ≤ K₀ + 2 * ℓ + 3) ∧
        (∃ s, R.z₀ = cb ++ s ∧ s.length ≤ K₀ + 2 * ℓ + 3) := by
    rintro y z ⟨s, rfl, hs⟩ ⟨s', rfl, hs'⟩ R ⟨u, hu, hul⟩ ⟨u', hu', hul'⟩
    exact ⟨⟨s ++ u, by rw [hu]; simp, by simp; omega⟩,
        ⟨s' ++ u', by rw [hu']; simp, by simp; omega⟩⟩
  by_cases hG : edist T₀ p q - edist T₁ p₁ q₁ = 0
  swap
  · obtain ⟨R, hR, hy, hz, hin⟩ := descent ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hnd₁ hMa hMb hSD₀ hSD₁
      hp hq hP hPS hQ hQS hshp hshq hG
    obtain ⟨s, hs, hsl⟩ := depthP
    obtain ⟨s', hs', hsl'⟩ := depthQ
    obtain ⟨g1, g2⟩ := glue ⟨s, hs, by omega⟩ ⟨s', hs', by omega⟩ R hy hz
    exact ⟨R, lt_of_lt_of_le (abs_pos.mpr hG) hR, g1, g2, hin⟩
  have hG0 : edist T₀ p q = edist T₁ p₁ q₁ := by linarith
  obtain ⟨tp, htp⟩ := Option.isSome_iff_exists.mp (hp.valid hL₀ hL₁).1
  obtain ⟨tq, htq⟩ := Option.isSome_iff_exists.mp (hq.valid hL₀ hL₁).1
  have near : ∀ {c v : List Bool} {tc tv : RTree X}, usub T₀ c = some tc → usub T₀ v = some tv →
      (∃ s, v = c ++ s ∧ s.length ≤ 1) → edist T₀ v c ≤ g := by
    rintro c v tc tv htc htv ⟨s, rfl, hs⟩
    rcases s with _ | ⟨b, s⟩
    · rw [List.append_nil, edist_self]; exact hg0
    · have hs0 : s = [] := by
        cases s with
        | nil => rfl
        | cons _ _ => simp at hs
      subst hs0
      have h1 := edist_le hT₀g htc htv
      have h2 : (gdist c (c ++ [b]) : ℝ) ≤ 1 := by exact_mod_cast gdist_child c b
      rw [edist_comm]; nlinarith
  have hqc := near htcb htq depthQ
  have hpc := near htca htp depthP
  obtain ⟨y, y₁, Y, hY, hYC, hya, hcy, hshy, gy, hyd⟩ := deep_good_vertex ℓ M hpos₀ hpos₁ hL₀ hL₁
    hℓ hnd₀ hf hT₀f hT₀g hca hcb (by rw [edist_comm]; exact hL) hMa hSD₁ hP hPC hp hshp gp hpw
    hQ hQC hq gq hqc hG0 hK₀ ha
  obtain ⟨z, z₁, Z, hZ, hZC, hzb, hcz, hshz, gz, hzd⟩ := deep_good_vertex ℓ M hpos₀ hpos₁ hL₀ hL₁
    hℓ hnd₀ hf hT₀f hT₀g hcb hca hL hMb hSD₁' hQ hQC hq hshq gq hqw
    hP hPC hp gp hpc (by rw [edist_comm T₀ q p, edist_comm T₁ q₁ p₁]; exact hG0) hK₀ hb
  -- the root-distance difference at the deep vertices is that of the two leaves
  have hYS : ∀ x ∈ Y.labels, x ∈ Sa := fun x hx => List.mem_toFinset.mpr (hYC x hx)
  have hZS : ∀ x ∈ Z.labels, x ∈ Sb := fun x hx => List.mem_toFinset.mpr (hZC x hx)
  have haS : a ∈ Sa := List.mem_toFinset.mpr ha
  have hbS : b ∈ Sb := List.mem_toFinset.mpr hb
  obtain ⟨ty, hty⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).1
  obtain ⟨tz, htz⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).1
  obtain ⟨ty1, hty1⟩ := Option.isSome_iff_exists.mp (hcy.valid hL₀ hL₁).2
  obtain ⟨tz1, htz1⟩ := Option.isSome_iff_exists.mp (hcz.valid hL₀ hL₁).2
  have hyz : Incomp y z := by
    obtain ⟨s, rfl, -⟩ := hyd
    obtain ⟨s', rfl, -⟩ := hzd
    constructor
    · intro h; exact hinc.1 ((List.prefix_append ca s).trans h |> fun h' =>
        (prefix_or_prefix h' (List.prefix_append cb s')).elim id (fun h'' => absurd h'' hinc.2))
    · intro h; exact hinc.2 ((List.prefix_append cb s').trans h |> fun h' =>
        (prefix_or_prefix h' (List.prefix_append ca s)).elim id (fun h'' => absurd h'' hinc.1))
  have o1 : btw (uaddr T₀ a) y z := btw_below hya hyz.1
  have o2 : btw (uaddr T₀ b) z y := btw_below hzb hyz.2
  have hyz0 : y ≠ z := fun h => hyz.1 (h ▸ List.prefix_refl _)
  have e0 := edist_order (usub_uaddr (hL₀ a)) hty htz (usub_uaddr (hL₀ b)) o1 o2 hyz0
  have p1 : btw (uaddr T₁ a) y₁ z₁ := hcz.btw_of_all₁ hL₁ fun b' hb' => gy a haS hya b' hb'
  have p2 : btw (uaddr T₁ b) z₁ y₁ := hcy.btw_of_all₁ hL₁ fun a' ha' => gz b hbS hzb a' ha'
  have dy := hcy.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMa haS
  have dz := hcz.dist_eq hpos₀ hpos₁ hL₀ hL₁ hMb hbS
  have hGyz : edist T₀ y z - edist T₁ y₁ z₁ ≠ 0 := by
    by_cases h1 : y₁ = z₁
    · rw [h1, edist_self, sub_zero]
      exact (edist_pos hpos₀ hty htz hyz0).ne'
    · have e1 := edist_order (usub_uaddr (hL₁ a)) hty1 htz1 (usub_uaddr (hL₁ b)) p1 p2 h1
      intro h
      apply hab
      have k1 : edist T₁ (uaddr T₁ a) y₁ = edist T₀ (uaddr T₀ a) y := by
        rw [edist_comm, dy, edist_comm]
      linarith
  obtain ⟨R, hR, hy', hz', hin⟩ := descent ℓ M hpos₀ hpos₁ hL₀ hL₁ hℓ hnd₀ hnd₁ hMa hMb hSD₀ hSD₁
    hcy hcz hY hYS hZ hZS hshy hshz hGyz
  obtain ⟨g1, g2⟩ := glue hyd hzd R hy' hz'
  exact ⟨R, lt_of_lt_of_le (abs_pos.mpr hGyz) hR, g1, g2, hin⟩

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
