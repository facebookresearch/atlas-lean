/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.BlowupBound

/-!
# Charging the non-candidate edges

Every edge of `T⁰` that is not a candidate edge lies within `2ℓ` levels of a non-green
`ℓ`-vertex: a red or yellow vertex, or the virtual root.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]
  {T : UTree X}

/- **Up one level**: a leaf of the pruned subtree at a child is a leaf of the pruned subtree at
the parent, unless the parent is a non-green `ℓ`-vertex. -/
theorem gpA_up (hℓ : 1 ≤ ℓ) {p : List Bool} {a c : ℝ} {l r : RTree X}
    (hp : usub T p = some (.node a l c r)) {b : Bool} {W : RTreeU X}
    (hW : gpA ℓ M T (p ++ [b]) = some W) {x : X} (hx : x ∈ W.labels) :
    (gpA ℓ M T p = none ∧ p.length % ℓ = 0) ∨ ∃ W', gpA ℓ M T p = some W' ∧ x ∈ W'.labels := by
  have hmem : x ∈ oLabels (comb a (gpA ℓ M T (p ++ [false])) c (gpA ℓ M T (p ++ [true]))) := by
    rw [oLabels_comb, List.mem_append]
    cases b
    · left; rw [hW]; exact hx
    · right; rw [hW]; exact hx
  rcases hQ : comb a (gpA ℓ M T (p ++ [false])) c (gpA ℓ M T (p ++ [true])) with _ | Q
  · rw [hQ] at hmem; simp at hmem
  · rw [hQ, oLabels_some] at hmem
    rw [gpA_node (M := M) hℓ hp, hQ]
    split_ifs with hoff
    · rcases hf : Option.filter _ (some Q) with _ | Q'
      · exact Or.inl ⟨rfl, (offs_eq_iff hℓ _).mp hoff⟩
      · right
        refine ⟨Q', rfl, ?_⟩
        have := (Option.filter_eq_some_iff.mp hf).1
        cases this; exact hmem
    · exact Or.inr ⟨Q, rfl, hmem⟩

omit [DecidableEq X] in
theorem node_of_child {p : List Bool} (hp : p ≠ []) {b : Bool} (h : (usub T (p ++ [b])).isSome) :
    ∃ a l c r, usub T p = some (.node a l c r) := by
  rw [usub_append hp] at h
  rcases hp' : usub T p with _ | ⟨y⟩ | ⟨a, l, c, r⟩
  · rw [hp'] at h; simp at h
  · rw [hp'] at h; cases b <;> simp [rsub] at h
  · exact ⟨a, l, c, r, rfl⟩

/- **Up across a block**: a leaf of a pruned subtree reaches the pruned subtree at an ancestor
when no `ℓ`-level lies strictly between them. -/
theorem gpA_up_iter (hℓ : 1 ≤ ℓ) {u : List Bool} (hu : u ≠ []) {U : RTreeU X}
    (hU : gpA ℓ M T u = some U) :
    ∀ (s : List Bool) {W : RTreeU X}, gpA ℓ M T (u ++ s) = some W →
      (∀ k, u.length < k → k < (u ++ s).length → k % ℓ ≠ 0) → ∀ {x : X}, x ∈ W.labels →
        x ∈ U.labels := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro W hW _ x hx; rw [List.append_nil, hU] at hW; cases hW; exact hx
  | append_singleton s b ih =>
    intro W hW hlev x hx
    have hs : (usub T (u ++ s ++ [b])).isSome := by
      obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hW; rw [← List.append_assoc] at ht; rw [ht]; rfl
    obtain ⟨a, l, c, r, hn⟩ := node_of_child (by simp [hu]) hs
    rw [← List.append_assoc] at hW
    rcases gpA_up ℓ M hℓ hn hW hx with ⟨h0, hl⟩ | ⟨W', hW', hx'⟩
    · -- the parent is an `ℓ`-level: it is `u`
      by_cases hsn : s = []
      · subst hsn; rw [List.append_nil, hU] at h0; cases h0
      · exfalso
        have := List.length_pos_of_ne_nil hsn
        exact hlev (u ++ s).length (by simp; omega) (by simp) hl
    · exact ih hW' (fun k hk1 hk2 => hlev k hk1 (by simp at hk2 ⊢; omega)) hx'

/- **Up along a path**: a leaf of a pruned subtree reaches the pruned subtree at an ancestor
when every `ℓ`-vertex strictly between them is green. -/
theorem gpA_up_path (hℓ : 1 ≤ ℓ) {u : List Bool} (hu : u ≠ []) {U : RTreeU X}
    (hU : gpA ℓ M T u = some U) :
    ∀ (s : List Bool) {W : RTreeU X}, gpA ℓ M T (u ++ s) = some W →
      (∀ s', s' <+: s → s' ≠ [] → s' ≠ s → (u ++ s').length % ℓ = 0 →
        (gpA ℓ M T (u ++ s')).isSome) → ∀ {x : X}, x ∈ W.labels → x ∈ U.labels := by
  intro s
  induction s using List.reverseRecOn with
  | nil => intro W hW _ x hx; rw [List.append_nil, hU] at hW; cases hW; exact hx
  | append_singleton s b ih =>
    intro W hW hlev x hx
    have hs : (usub T (u ++ s ++ [b])).isSome := by
      obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hW; rw [← List.append_assoc] at ht; rw [ht]; rfl
    obtain ⟨a, l, c, r, hn⟩ := node_of_child (by simp [hu]) hs
    rw [← List.append_assoc] at hW
    rcases gpA_up ℓ M hℓ hn hW hx with ⟨h0, hl⟩ | ⟨W', hW', hx'⟩
    · by_cases hsn : s = []
      · subst hsn; rw [List.append_nil, hU] at h0; cases h0
      · exfalso
        have := hlev s (List.prefix_append _ _) hsn (by simp) hl
        rw [h0] at this; exact absurd this (by simp)
    · refine ih hW' (fun s' h1 h2 h3 h4 => hlev s' (h1.trans (List.prefix_append _ _)) h2
        (fun h => ?_) h4) hx'
      have e1 := congrArg List.length h
      have e2 := h1.length_le
      simp at e1; omega

/- **Down to an `ℓ`-level**: below an internal vertex that is not green there is a non-green
internal `ℓ`-vertex at most `ℓ` levels down. -/
theorem ng_below (hℓ : 1 ≤ ℓ) :
    ∀ (m : ℕ) {v : List Bool}, v ≠ [] → (v.length % ℓ = 0 ∨ v.length % ℓ + m = ℓ) →
      gpA ℓ M T v = none → (∃ a l c r, usub T v = some (.node a l c r)) →
      ∃ w, v <+: w ∧ w.length ≤ v.length + m ∧ w.length % ℓ = 0 ∧
        (∃ a l c r, usub T w = some (.node a l c r)) ∧ gpA ℓ M T w = none := by
  intro m
  induction m with
  | zero =>
    intro v hv hm h0 hn
    have hlt := Nat.mod_lt v.length (by omega : 0 < ℓ)
    have : v.length % ℓ = 0 := by omega
    exact ⟨v, List.prefix_refl _, le_rfl, this, hn, h0⟩
  | succ m ih =>
    intro v hv hm h0 hn
    by_cases hl : v.length % ℓ = 0
    · exact ⟨v, List.prefix_refl _, by omega, hl, hn, h0⟩
    · obtain ⟨a, l, c, r, hn'⟩ := hn
      rw [gpA_node (M := M) hℓ hn', ite_eq_right (fun h => hl ((offs_eq_iff hℓ _).mp h))] at h0
      have hc0 : gpA ℓ M T (v ++ [false]) = none := by
        rcases h : gpA ℓ M T (v ++ [false]) with _ | L
        · rfl
        · rw [h] at h0
          rcases h2 : gpA ℓ M T (v ++ [true]) with _ | R <;> rw [h2] at h0 <;> simp [comb] at h0
      have hl' := (usub_append_node hn').1
      have hint : ∃ a l c r, usub T (v ++ [false]) = some (.node a l c r) := by
        rcases l with z | ⟨a', l', c', r'⟩
        · simp [gpA, hl', gp] at hc0
        · exact ⟨a', l', c', r', hl'⟩
      have hmod : (v ++ [false]).length % ℓ = 0 ∨ (v ++ [false]).length % ℓ + m = ℓ := by
        simp only [List.length_append, List.length_singleton]
        rcases hm with hm | hm
        · exact absurd hm hl
        · have hℓ2 : 2 ≤ ℓ := by
            by_contra h; have : ℓ = 1 := by omega
            subst this; exact hl (Nat.mod_one _)
          have h1 : (v.length + 1) % ℓ = (v.length % ℓ + 1) % ℓ := by
            rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : 1 < ℓ)]
          rw [h1]
          rcases Nat.eq_zero_or_pos m with hm0 | hm0
          · left; rw [show v.length % ℓ + 1 = ℓ by omega, Nat.mod_self]
          · right; rw [Nat.mod_eq_of_lt (by omega)]; omega
      obtain ⟨w, hw, hwl, hwm, hwn, hw0⟩ := ih (by simp) hmod hc0 hint
      exact ⟨w, (List.prefix_append _ _).trans hw, by simp at hwl; omega, hwm, hwn, hw0⟩

omit [DecidableEq X] in
theorem mem_nodeAddrs {t : RTree X} {q : List Bool} :
    q ∈ nodeAddrs t ↔ ∃ a l b r, rsub t q = some (.node a l b r) := by
  induction t generalizing q with
  | leaf x => rcases q with _ | ⟨c, q⟩ <;> simp [nodeAddrs, rsub]
  | node a l b r ihl ihr =>
    simp only [nodeAddrs, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
      Function.Embedding.coeFn_mk]
    rcases q with _ | ⟨c, q⟩
    · simp [rsub]
    · cases c <;> simp [rsub, ihl, ihr]

open scoped Classical in
/- **A non-green internal `ℓ`-vertex is red or yellow.** -/
theorem ng_mem (hℓ : 1 ≤ ℓ) {u : List Bool} (hu : u ≠ []) {a c : ℝ} {l r : RTree X}
    (hn : usub T u = some (.node a l c r)) (hl : u.length % ℓ = 0) (h0 : gpA ℓ M T u = none) :
    u ∈ RedSet ℓ M T ∪ YellowSet ℓ M T := by
  have hoff : (nextR ℓ)^[u.length] ℓ = ℓ := by
    rw [← offs_eq_iterate ℓ hℓ]; exact (offs_eq_iff hℓ _).mpr hl
  have hmem : u ∈ nodeAddrs (root0 T) := mem_nodeAddrs.mpr ⟨a, l, c, r, by
    rw [rsub_root0 T hu]; exact hn⟩
  have hroot : rsub (root0 T) u = some (.node a l c r) := by rw [rsub_root0 T hu]; exact hn
  have hch : ∀ b : Bool, gpA ℓ M T (u ++ [b]) = gp ℓ M (nextR ℓ ℓ) (if b then r else l) := by
    intro b
    have hc := rsub_root0_append hroot b
    simp only [gpA, hc, Option.bind_some, List.length_append, List.length_singleton,
      offs_succ hℓ, (offs_eq_iff hℓ _).mpr hl]
  rw [gpA_node (M := M) hℓ hn, ite_eq_left ((offs_eq_iff hℓ _).mpr hl), hch false, hch true] at h0
  simp only [ite_false, ite_true, Bool.false_eq_true] at h0
  simp only [RedSet, YellowSet, Finset.mem_union, Finset.mem_filter, NodeP]
  rcases hw : comb a (gp ℓ M (nextR ℓ ℓ) l) c (gp ℓ M (nextR ℓ ℓ) r) with _ | p
  · right
    refine ⟨hmem, a, l, c, r, hroot, ?_⟩
    rw [hoff]
    refine ⟨rfl, fun ⟨p, hp, _⟩ => ?_⟩
    simp only [wb] at hp; rw [hw] at hp; cases hp
  · rw [hw] at h0
    have hnot : ¬(2 ^ ℓ - 1 ≤ cnt p ℓ ∧ M p.labels.toFinset) := by
      intro h; simp [Option.filter, h] at h0
    by_cases hcnt : 2 ^ ℓ - 1 ≤ cnt p ℓ
    · left
      refine ⟨hmem, a, l, c, r, hroot, ?_⟩
      rw [hoff]
      exact ⟨rfl, p, by simp only [wb]; exact hw, hcnt, fun hM => hnot ⟨hcnt, hM⟩⟩
    · right
      refine ⟨hmem, a, l, c, r, hroot, ?_⟩
      rw [hoff]
      refine ⟨rfl, fun ⟨p', hp', hc'⟩ => ?_⟩
      simp only [wb] at hp'; rw [hw] at hp'; cases hp'; exact hcnt hc'

/- A charge target near an edge: an ancestor at most `2ℓ` levels up, or a vertex below the
parent at most `ℓ` levels below the edge. -/
def Near (u v : List Bool) : Prop :=
  (u <+: v ∧ v.length ≤ u.length + 2 * ℓ) ∨ (par v <+: u ∧ u.length ≤ v.length + ℓ + 1)

open scoped Classical in
/- Below a valid vertex that is not green there is a red or yellow vertex at most `ℓ` levels
down. -/
theorem ng_of_none (hℓ : 1 ≤ ℓ) {z : List Bool} (hz : z ≠ []) (hzv : (usub T z).isSome)
    (h0 : gpA ℓ M T z = none) :
    ∃ w ∈ insert [] (RedSet ℓ M T ∪ YellowSet ℓ M T), z <+: w ∧ w.length ≤ z.length + ℓ := by
  have hn : ∃ a l c r, usub T z = some (.node a l c r) := by
    rcases hu : usub T z with _ | ⟨y⟩ | ⟨a, l, c, r⟩
    · rw [hu] at hzv; simp at hzv
    · simp [gpA, hu, gp] at h0
    · exact ⟨a, l, c, r, rfl⟩
  have hlt := Nat.mod_lt z.length (by omega : 0 < ℓ)
  obtain ⟨w, hzw, hwl, hwm, ⟨a, l, c, r, hwn⟩, hw0⟩ := ng_below ℓ M hℓ
    (if z.length % ℓ = 0 then 0 else ℓ - z.length % ℓ) hz
    (by split_ifs with h; exacts [Or.inl h, Or.inr (by omega)]) h0 hn
  have hw0' : w ≠ [] := fun h => hz (List.prefix_nil.mp (h ▸ hzw))
  refine ⟨w, Finset.mem_insert_of_mem (ng_mem ℓ M hℓ hw0' hwn hwm hw0), hzw, ?_⟩
  split_ifs at hwl <;> omega

omit [DecidableEq X] in
theorem uaddrs_props' {T : UTree X} {v : List Bool} (hv : v ∈ uaddrs T) :
    IsEdgeName v ∧ (usub T v).isSome := by
  simp only [uaddrs, List.mem_cons, List.mem_append, List.mem_map] at hv
  rcases hv with rfl | ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · exact ⟨⟨by simp, by simp⟩, by simp [usub, rsub]⟩
  · obtain ⟨hq0, hqs⟩ := (mem_raddrs_iff _ _).mp hq
    exact ⟨⟨by simp, by simpa using hq0⟩, by simpa [usub] using hqs⟩
  · obtain ⟨hq0, hqs⟩ := (mem_raddrs_iff _ _).mp hq
    exact ⟨⟨by simp, by simp⟩, by simpa [usub] using hqs⟩

section charge

variable {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)

theorem lpar_facts (hℓ : 1 ≤ ℓ) {v : List Bool} (hv : v ≠ []) :
    lpar ℓ v <+: v ∧ (lpar ℓ v).length % ℓ = 0 ∧ (lpar ℓ v).length < v.length ∧
      v.length ≤ (lpar ℓ v).length + ℓ := by
  have hk := Nat.div_mul_le_self (v.length - 1) ℓ
  have hk2 := Nat.lt_div_mul_add (a := v.length - 1) (b := ℓ) (by omega)
  have hpos := List.length_pos_of_ne_nil hv
  have hl : (lpar ℓ v).length = (v.length - 1) / ℓ * ℓ := by
    simp only [lpar, List.length_take]; omega
  refine ⟨List.take_prefix _ _, by rw [hl]; exact Nat.mul_mod_left _ _, by omega, by omega⟩

include hL₀ hnd₀ in
/- Leaves of a pruned subtree inside a cluster belong to that cluster. -/
theorem croot_of_gpA (hℓ : 1 ≤ ℓ) {u : List Bool} (hu : u ≠ []) (hul : u.length % ℓ = 0)
    {U : RTreeU X} (hU : gpA ℓ M T₀ u = some U) {x y : X} (hx : x ∈ U.labels)
    (hy : y ∈ U.labels) : croot ℓ M T₀ y = croot ℓ M T₀ x := by
  have qual : ∀ {z : X}, z ∈ U.labels → croot ℓ M T₀ z <+: u := fun {z} hz =>
    croot_le ℓ M hL₀ ⟨hu, (gpA_labels_below ℓ M hnd₀ hU hz).2, Or.inl hul, U, hU, hz⟩
  have below : ∀ {z : X}, z ∈ U.labels → u <+: uaddr T₀ z := fun hz =>
    (gpA_labels_below ℓ M hnd₀ hU hz).2
  by_contra hne
  rcases prefix_or_prefix (qual hy) (qual hx) with h | h
  · obtain ⟨P, hP, -, hyP⟩ := clLeaves_spec ℓ M hL₀ y
    exact not_below_croot ℓ M hL₀ hnd₀ hℓ hP h hne hyP ((qual hx).trans (below hy))
  · obtain ⟨P, hP, -, hxP⟩ := clLeaves_spec ℓ M hL₀ x
    exact not_below_croot ℓ M hL₀ hnd₀ hℓ hP h (Ne.symm hne) hxP ((qual hy).trans (below hx))

open scoped Classical in
include hL₀ hnd₀ in
/- **Charging a non-candidate edge** to a red or yellow vertex, or the virtual root, near it. -/
theorem charge (hℓ : 3 ≤ ℓ) {v : List Bool} (hv : v ∈ uaddrs T₀)
    (hnc : ¬CandE ℓ M T₀ T₁ v) :
    ∃ u ∈ insert [] (RedSet ℓ M T₀ ∪ YellowSet ℓ M T₀), Near ℓ u v := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨hE, hvs⟩ := uaddrs_props' hv
  obtain ⟨hu₁v, hmod, hlt, hle⟩ := lpar_facts ℓ hℓ1 hE.1
  set u₁ := lpar ℓ v with hu₁def
  by_cases hu0 : u₁ = []
  · refine ⟨[], Finset.mem_insert_self _ _, Or.inl ⟨List.nil_prefix, ?_⟩⟩
    rw [hu0] at hle; simp at hle; omega
  have hu₁len : ℓ ≤ u₁.length :=
    Nat.le_of_dvd (List.length_pos_of_ne_nil hu0) (Nat.dvd_of_mod_eq_zero hmod)
  have hvt : v ≠ [true] := by
    intro h; have := congrArg List.length h; simp at this; omega
  have hparv : par v <+: v := by simp only [par, hvt, ↓reduceIte]; exact List.dropLast_prefix v
  have hparlen : (par v).length + 1 = v.length := by
    simp only [par, hvt, ↓reduceIte, List.length_dropLast]
    have := List.length_pos_of_ne_nil hE.1; omega
  have hu₁p : u₁ <+: par v := List.prefix_of_prefix_length_le hu₁v hparv (by omega)
  -- `u₁` is internal
  obtain ⟨b0, hb0⟩ : ∃ b, u₁ ++ [b] <+: v := by
    obtain ⟨s, hs⟩ := hu₁v
    rcases s with _ | ⟨b, s⟩
    · simp only [List.append_nil] at hs; rw [hs] at hlt; omega
    · exact ⟨b, ⟨s, by rw [← hs]; simp⟩⟩
  obtain ⟨a, l, c, r, hu₁n⟩ := node_of_child hu0 (usub_isSome_of_prefix hb0 (by simp) hvs)
  by_cases hg : gpA ℓ M T₀ u₁ = none
  · exact ⟨u₁, Finset.mem_insert_of_mem (ng_mem ℓ M hℓ1 hu0 hu₁n hmod hg), Or.inl ⟨hu₁v, by omega⟩⟩
  obtain ⟨U, hU⟩ := Option.ne_none_iff_exists'.mp hg
  -- a vertex below `u₁` with no leaf of `U` below it is not green
  have noneOf : ∀ s, s ≠ [] → (usub T₀ (u₁ ++ s)).isSome →
      (∀ y ∈ U.labels, ¬(u₁ ++ s) <+: uaddr T₀ y) →
      (∀ s', s' <+: s → s' ≠ [] → s' ≠ s → (u₁ ++ s').length % ℓ = 0 →
        (gpA ℓ M T₀ (u₁ ++ s')).isSome) → gpA ℓ M T₀ (u₁ ++ s) = none := by
    intro s hs hsv hno hlev
    by_contra h
    obtain ⟨Z, hZ⟩ := Option.ne_none_iff_exists'.mp h
    obtain ⟨y, hy⟩ := List.exists_mem_of_ne_nil _ (labels_ne_nil' Z)
    exact hno y (gpA_up_path ℓ M hℓ1 hu0 hU s hZ hlev hy) (gpA_labels_below ℓ M hnd₀ hZ hy).2
  -- no `ℓ`-level lies strictly between `u₁` and `v`
  have nolev : ∀ s', s' ≠ [] → (u₁ ++ s').length < v.length → (u₁ ++ s').length % ℓ ≠ 0 := by
    intro s' hs' hl hm
    have h1 : u₁.length < (u₁ ++ s').length := by
      simp only [List.length_append, lt_add_iff_pos_right]; exact List.length_pos_of_ne_nil hs'
    obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hmod
    obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hm
    have : q < q' := by
      by_contra hc; push Not at hc; have := Nat.mul_le_mul_left ℓ hc; omega
    have : (q + 1) ≤ q' := this
    have := Nat.mul_le_mul_left ℓ this
    rw [mul_add, mul_one] at this
    omega
  obtain ⟨sv, hsv⟩ := hu₁v
  by_cases hx : ∃ x ∈ U.labels, v <+: uaddr T₀ x
  · obtain ⟨x, hxU, hvx⟩ := hx
    have hu₁v' : u₁ <+: v := ⟨sv, hsv⟩
    have hcu : croot ℓ M T₀ x <+: u₁ :=
      croot_le ℓ M hL₀ ⟨hu0, hu₁v'.trans hvx, Or.inl hmod, U, hU, hxU⟩
    obtain ⟨C, hC, hxC, hsh⟩ := croot_shape ℓ M hL₀ hnd₀ hℓ x
    obtain ⟨hcl, hcb⟩ : (croot ℓ M T₀ x).length % ℓ = 0 ∧
        ∀ b, ∃ y ∈ C.labels, croot ℓ M T₀ x ++ [b] <+: uaddr T₀ y := by
      rcases hsh with ⟨z, rfl, hcz⟩ | ⟨h1, -, -, h2⟩
      · exfalso
        simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hxC
        subst hxC
        have l1 := hcu.length_le
        have l2 := hvx.length_le
        rw [hcz] at l1; omega
      · exact ⟨h1, h2⟩
    set c := croot ℓ M T₀ x with hcdef
    have hc0 : c ≠ [] := (croot_spec ℓ M hL₀ x).1
    have hcR : c ∈ CR ℓ M T₀ := Finset.mem_image_of_mem _ (List.mem_toFinset.mpr (hL₀ x))
    have hS : ∀ y, y ∈ Scl ℓ M T₀ c ↔ y ∈ C.labels := by
      intro y
      rw [hcdef, scl_croot ℓ M hL₀ hnd₀ hℓ1 x]
      obtain ⟨P, hP, hPx, -⟩ := clLeaves_spec ℓ M hL₀ x
      rw [hC] at hP; cases hP
      rw [hPx, List.mem_toFinset]
    have hUS : ∀ y ∈ U.labels, y ∈ Scl ℓ M T₀ c := fun y hy =>
      Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr (hL₀ y),
        croot_of_gpA ℓ M hL₀ hnd₀ hℓ1 hu0 hmod hU hxU hy⟩
    have hpath : ∀ p, u₁ <+: p → p <+: uaddr T₀ x → (gpA ℓ M T₀ p).isSome := by
      intro p hp hpx
      obtain ⟨s, rfl⟩ := hp
      obtain ⟨Q, hQ, -, -⟩ := gpA_desc ℓ M hℓ1 hnd₀ s hU hxU hpx
      rw [hQ]; rfl
    have outside : ∀ z, c <+: z → z ≠ c → ∃ y ∈ Scl ℓ M T₀ c, ¬z <+: uaddr T₀ y := by
      intro z hcz hzc
      obtain ⟨b, hb⟩ := exists_child_prefix hcz (Ne.symm hzc)
      obtain ⟨y, hy, hby⟩ := hcb (!b)
      refine ⟨y, (hS y).mpr hy, fun h => ?_⟩
      have := prefix_singleton_eq (hb.trans h) hby
      cases b <;> simp at this
    have mkV : ∀ z, (∃ y ∈ Scl ℓ M T₀ c, z ++ [false] <+: uaddr T₀ y) →
        (∃ y ∈ Scl ℓ M T₀ c, z ++ [true] <+: uaddr T₀ y) →
        (∃ y ∈ Scl ℓ M T₀ c, ¬z <+: uaddr T₀ y) → VertC ℓ M T₀ T₁ c z := by
      rintro z ⟨a1, ha1, h1⟩ ⟨a2, ha2, h2⟩ ⟨a3, ha3, h3⟩
      exact ⟨_, Or.inr ⟨a1, ha1, a2, ha2, a3, ha3, h1, h2, h3, rfl⟩⟩
    have hnc' : ¬(VertC ℓ M T₀ T₁ c (par v) ∧ VertC ℓ M T₀ T₁ c v) := fun h => hnc ⟨c, hcR, h⟩
    have hcv : c <+: v := hcu.trans hu₁v'
    have hxS : x ∈ Scl ℓ M T₀ c := hUS x hxU
    -- a missing side below `q ∈ {par v, v}` gives a non-green vertex near `v`
    have side : ∀ q b, u₁ <+: q → q <+: v → (usub T₀ (q ++ [b])).isSome →
        (∀ y ∈ Scl ℓ M T₀ c, ¬(q ++ [b]) <+: uaddr T₀ y) →
        ∃ w ∈ insert [] (RedSet ℓ M T₀ ∪ YellowSet ℓ M T₀), q ++ [b] <+: w ∧
          w.length ≤ q.length + 1 + ℓ := by
      intro q b hu₁q hqv hzv hno
      obtain ⟨s, hs⟩ := hu₁q
      have h0 : gpA ℓ M T₀ (q ++ [b]) = none := by
        rw [← hs, List.append_assoc]
        refine noneOf (s ++ [b]) (by simp) (by rw [← List.append_assoc, hs]; exact hzv)
          (fun y hy => by rw [← List.append_assoc, hs]; exact hno y (hUS y hy)) ?_
        intro s' h1 h2 h3 h4
        refine hpath _ (List.prefix_append _ _) ?_
        have hle : s'.length ≤ s.length := by
          have := h1.length_le
          have : s'.length ≠ (s ++ [b]).length := fun h => h3 (h1.eq_of_length h)
          simp at *; omega
        have : s' <+: s := List.prefix_of_prefix_length_le h1 (List.prefix_append _ _) hle
        exact ((List.prefix_append_right_inj u₁).mpr this).trans (hs ▸ hqv.trans hvx)
      obtain ⟨w, hw, hzw, hwl⟩ := ng_of_none ℓ M hℓ1 (by simp) hzv h0
      exact ⟨w, hw, hzw, by simp at hwl; omega⟩
    have hparc : c <+: par v := hcu.trans hu₁p
    obtain ⟨a', l', c', r', hpn⟩ : ∃ a l c r, usub T₀ (par v) = some (.node a l c r) := by
      obtain ⟨b, hb⟩ : ∃ b, v = par v ++ [b] := ⟨v.getLast hE.1, by
        simp only [par, hvt, ↓reduceIte]; exact (List.dropLast_append_getLast hE.1).symm⟩
      exact node_of_child (fun h => hc0 (List.prefix_nil.mp (h ▸ hparc))) (hb ▸ hvs)
    by_cases hVv : VertC ℓ M T₀ T₁ c v
    · have hVp : ¬VertC ℓ M T₀ T₁ c (par v) := fun h => hnc' ⟨h, hVv⟩
      by_cases hpc : par v = c
      · -- the edge leaves the cluster root: charge the `ℓ`-parent of the root
        obtain ⟨hu'c, hu'm, hu'lt, hu'le⟩ := lpar_facts ℓ hℓ1 hc0
        have hu'eq : (lpar ℓ c).length + ℓ = c.length := by
          obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hcl
          obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero hu'm
          have h1 : q' < q := Nat.lt_of_mul_lt_mul_left (a := ℓ) (by rw [← hq, ← hq']; exact hu'lt)
          have h2 : q ≤ q' + 1 := Nat.le_of_mul_le_mul_left
            (by rw [mul_add, mul_one, ← hq, ← hq']; exact hu'le) (by omega)
          have : q = q' + 1 := by omega
          rw [hq, hq', this, mul_add, mul_one]
        have hpcl := congrArg List.length hpc
        refine ⟨lpar ℓ c, ?_, Or.inl ⟨hu'c.trans (hpc ▸ hparv), by omega⟩⟩
        by_cases hu'0 : lpar ℓ c = []
        · rw [hu'0]; exact Finset.mem_insert_self _ _
        · obtain ⟨s, hs⟩ := hu'c
          have hs0 : s ≠ [] := by
            rintro rfl; simp only [List.append_nil] at hs; rw [hs] at hu'lt; omega
          obtain ⟨b, hb⟩ : ∃ b, lpar ℓ c ++ [b] <+: c := by
            rcases s with _ | ⟨b, s'⟩
            · exact absurd rfl hs0
            · exact ⟨b, ⟨s', by simp only [List.append_assoc, List.singleton_append]; exact hs⟩⟩
          have hcv' : (usub T₀ c).isSome := usub_isSome_of_prefix hcv hc0 hvs
          obtain ⟨a'', l'', c'', r'', hun⟩ :=
            node_of_child hu'0 (usub_isSome_of_prefix hb (by simp) hcv')
          refine Finset.mem_insert_of_mem (ng_mem ℓ M hℓ1 hu'0 hun hu'm ?_)
          by_contra hne
          obtain ⟨U', hU'⟩ := Option.ne_none_iff_exists'.mp hne
          obtain ⟨-, -, -, C', hC', hxC'⟩ := croot_spec ℓ M hL₀ x
          have hC'' : gpA ℓ M T₀ (lpar ℓ c ++ s) = some C' := by rw [hs]; exact hC'
          have hxU' : x ∈ U'.labels := by
            refine gpA_up_path ℓ M hℓ1 hu'0 hU' s hC'' ?_ hxC'
            intro s'' h1 h2 h3 h4
            exfalso
            have k1 : (lpar ℓ c).length < (lpar ℓ c ++ s'').length := by
              simp only [List.length_append, lt_add_iff_pos_right]
              exact List.length_pos_of_ne_nil h2
            have k2 : (lpar ℓ c ++ s'').length < c.length := by
              have e := congrArg List.length hs
              have := h1.length_le
              have : s''.length ≠ s.length := fun h => h3 (h1.eq_of_length h)
              simp at e ⊢; omega
            obtain ⟨q, hq⟩ := Nat.dvd_of_mod_eq_zero hu'm
            obtain ⟨q', hq'⟩ := Nat.dvd_of_mod_eq_zero h4
            have h5 : q < q' := Nat.lt_of_mul_lt_mul_left (a := ℓ) (by rw [← hq, ← hq']; exact k1)
            have := Nat.mul_le_mul_left ℓ (Nat.succ_le_of_lt h5)
            rw [Nat.mul_succ, ← hq, ← hq'] at this
            omega
          have := (croot_le ℓ M hL₀ ⟨hu'0, List.IsPrefix.trans (⟨s, hs⟩ : lpar ℓ c <+: c)
            (hcv.trans hvx), Or.inl hu'm, U', hU', hxU'⟩).length_le
          have h' : c.length ≤ (lpar ℓ c).length := this
          omega
      · -- a missing side below the parent
        obtain ⟨b, hb⟩ : ∃ b, v = par v ++ [b] := ⟨v.getLast hE.1, by
          simp only [par, hvt, ↓reduceIte]; exact (List.dropLast_append_getLast hE.1).symm⟩
        have hbx : par v ++ [b] <+: uaddr T₀ x := hb ▸ hvx
        have hno : ∀ y ∈ Scl ℓ M T₀ c, ¬(par v ++ [!b]) <+: uaddr T₀ y := by
          intro y hy hpy
          apply hVp
          refine mkV _ ?_ ?_ (outside _ hparc hpc)
          · cases b
            · exact ⟨x, hxS, hbx⟩
            · exact ⟨y, hy, hpy⟩
          · cases b
            · exact ⟨y, hy, hpy⟩
            · exact ⟨x, hxS, hbx⟩
        have hzv : (usub T₀ (par v ++ [!b])).isSome := by
          have := usub_append_node hpn
          cases b
          · simp only [Bool.not_false]; rw [this.2]; rfl
          · simp only [Bool.not_true]; rw [this.1]; rfl
        obtain ⟨w, hw, hzw, hwl⟩ := side (par v) (!b) hu₁p hparv hzv hno
        exact ⟨w, hw, Or.inr ⟨(List.prefix_append _ _).trans hzw, by omega⟩⟩
    · -- `v` itself has a missing side
      have hvne : v ≠ uaddr T₀ x := by
        intro h; apply hVv; rw [h]; exact ⟨_, Or.inl ⟨x, hxS, rfl, rfl⟩⟩
      obtain ⟨bx, hbx⟩ := exists_child_prefix hvx hvne
      obtain ⟨a'', l'', c'', r'', hvn⟩ := node_of_child hE.1 (b := bx)
        (usub_isSome_of_prefix hbx (by simp) (by rw [usub_uaddr (hL₀ x)]; rfl))
      have hno : ∀ y ∈ Scl ℓ M T₀ c, ¬(v ++ [!bx]) <+: uaddr T₀ y := by
        intro y hy hpy
        apply hVv
        refine mkV _ ?_ ?_ (outside _ hcv (fun h => by
          have := hcu.length_le; rw [← h] at this; omega))
        · cases bx
          · exact ⟨x, hxS, hbx⟩
          · exact ⟨y, hy, hpy⟩
        · cases bx
          · exact ⟨y, hy, hpy⟩
          · exact ⟨x, hxS, hbx⟩
      have hzv : (usub T₀ (v ++ [!bx])).isSome := by
        have := usub_append_node hvn
        cases bx
        · simp only [Bool.not_false]; rw [this.2]; rfl
        · simp only [Bool.not_true]; rw [this.1]; rfl
      obtain ⟨w, hw, hzw, hwl⟩ := side v (!bx) hu₁v' (List.prefix_refl _) hzv hno
      exact ⟨w, hw, Or.inr ⟨hparv.trans ((List.prefix_append _ _).trans hzw), by omega⟩⟩
  · -- no leaf of the green vertex below `v`: a non-green vertex below `v`
    push Not at hx
    have hsv0 : sv ≠ [] := by rintro rfl; simp only [List.append_nil] at hsv; rw [hsv] at hlt; omega
    have h0 : gpA ℓ M T₀ v = none := by
      rw [← hsv]
      refine noneOf sv hsv0 (by rw [hsv]; exact hvs) (fun y hy => by rw [hsv]; exact hx y hy) ?_
      intro s' h1 h2 h3 h4
      exact absurd h4 (nolev s' h2 (by
        rw [← hsv]; simp only [List.length_append, add_lt_add_iff_left]
        exact lt_of_le_of_ne h1.length_le (fun h => h3 (h1.eq_of_length h))))
    obtain ⟨w, hw, hvw, hwl⟩ := ng_of_none ℓ M hℓ1 hE.1 hvs h0
    exact ⟨w, hw, Or.inr ⟨hparv.trans hvw, by omega⟩⟩

end charge

/- The lists of bits of length at most `k`. -/
def allLists : ℕ → Finset (List Bool)
  | 0 => {[]}
  | k + 1 => insert [] ((allLists k).image (false :: ·) ∪ (allLists k).image (true :: ·))

theorem mem_allLists : ∀ {k : ℕ} {s : List Bool}, s.length ≤ k → s ∈ allLists k
  | 0, s, h => by simp [allLists, List.length_eq_zero_iff.mp (Nat.le_zero.mp h)]
  | k + 1, [], _ => by simp [allLists]
  | k + 1, b :: s, h => by
    simp only [allLists, Finset.mem_insert, Finset.mem_union, Finset.mem_image]
    right
    have hs : s ∈ allLists k := mem_allLists (by simp at h; omega)
    cases b
    · exact Or.inl ⟨s, hs, rfl⟩
    · exact Or.inr ⟨s, hs, rfl⟩

theorem card_allLists : ∀ k : ℕ, (allLists k).card + 1 ≤ 2 ^ (k + 1)
  | 0 => by simp [allLists]
  | k + 1 => by
    simp only [allLists]
    have h0 := Finset.card_insert_le ([] : List Bool)
      (((allLists k).image fun s : List Bool => false :: s) ∪
        ((allLists k).image fun s : List Bool => true :: s))
    have h := card_allLists k
    have := Finset.card_union_le ((allLists k).image fun s : List Bool => false :: s)
      ((allLists k).image fun s : List Bool => true :: s)
    have h1 := Finset.card_image_le (s := allLists k) (f := fun s : List Bool => false :: s)
    have h2 := Finset.card_image_le (s := allLists k) (f := fun s : List Bool => true :: s)
    rw [pow_succ]
    omega

open scoped Classical in
/- **Few edges near a vertex.** -/
theorem card_near (u : List Bool) (E : Finset (List Bool)) :
    (E.filter (Near ℓ u)).card ≤ 2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2 := by
  classical
  have hsub : E.filter (Near ℓ u) ⊆ (allLists (2 * ℓ)).image (u ++ ·) ∪
      (insert [] (insert [true] (((Finset.range (ℓ + 3)) ×ˢ ({false, true} : Finset Bool)).image
        fun kb => u.take (u.length - kb.1) ++ [kb.2]))) := by
    intro v hv
    simp only [Finset.mem_filter] at hv
    obtain ⟨-, hn⟩ := hv
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_product,
      Finset.mem_range, Finset.mem_insert, Finset.mem_singleton]
    rcases hn with ⟨⟨s, rfl⟩, hl⟩ | ⟨hp, hl⟩
    · left; exact ⟨s, mem_allLists (by simp at hl; omega), rfl⟩
    · right
      by_cases hv0 : v = []
      · exact Or.inl hv0
      right
      by_cases hvt : v = [true]
      · exact Or.inl hvt
      · right
        have hvne : v ≠ [] := hv0
        have hpar : par v = v.dropLast := by simp [par, hvt]
        rw [hpar] at hp
        refine ⟨(u.length - v.dropLast.length, v.getLast hvne),
            ⟨?_, by cases v.getLast hvne <;> simp⟩, ?_⟩
        · have := hp.length_le
          simp at hl ⊢; omega
        · dsimp only
          have := hp.length_le
          rw [Nat.sub_sub_self this, ← List.prefix_iff_eq_take.mp hp]
          exact List.dropLast_append_getLast hvne
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  have h1 := Finset.card_image_le (s := allLists (2 * ℓ)) (f := (u ++ ·))
  have h1' := card_allLists (2 * ℓ)
  have h2 := Finset.card_insert_le [true] ((((Finset.range (ℓ + 3)) ×ˢ
    ({false, true} : Finset Bool)).image fun kb => u.take (u.length - kb.1) ++ [kb.2]))
  have h2' := Finset.card_insert_le [] (insert [true] ((((Finset.range (ℓ + 3)) ×ˢ
    ({false, true} : Finset Bool)).image fun kb => u.take (u.length - kb.1) ++ [kb.2])))
  have h3 := Finset.card_image_le (s := (Finset.range (ℓ + 3)) ×ˢ ({false, true} : Finset Bool))
    (f := fun kb => u.take (u.length - kb.1) ++ [kb.2])
  rw [Finset.card_product, Finset.card_range] at h3
  have h4 : ({false, true} : Finset Bool).card = 2 := by decide
  rw [h4] at h3
  omega

open scoped Classical in
/- **Non-candidate edges are at most a constant times the red vertices (plus one).** -/
theorem card_nonCand {T₀ T₁ : UTree X} (hL₀ : ∀ x : X, x ∈ T₀.labels) (hnd₀ : T₀.labels.Nodup)
    (hℓ : 3 ≤ ℓ) :
    ((uaddrs T₀).filter fun v => ¬CandE ℓ M T₀ T₁ v).length ≤
      (2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2) * (1 + 2 * (RedSet ℓ M T₀).card) := by
  set E := (uaddrs T₀).toFinset
  have e1 : ((uaddrs T₀).filter fun v => ¬CandE ℓ M T₀ T₁ v).length =
      (E.filter fun v => ¬CandE ℓ M T₀ T₁ v).card := by
    rw [← List.toFinset_card_of_nodup ((uaddrs_nodup T₀).filter _), List.toFinset_filter]
    simp [E]
  rw [e1]
  set NG := insert [] (RedSet ℓ M T₀ ∪ YellowSet ℓ M T₀)
  have hsub : E.filter (fun v => ¬CandE ℓ M T₀ T₁ v) ⊆ NG.biUnion fun u => E.filter (Near ℓ u) := by
    intro v hv
    obtain ⟨hvE, hnc⟩ := Finset.mem_filter.mp hv
    obtain ⟨u, hu, hn⟩ := charge ℓ M hL₀ hnd₀ hℓ (List.mem_toFinset.mp hvE) hnc
    exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨hvE, hn⟩⟩
  have hNG : NG.card ≤ 1 + 2 * (RedSet ℓ M T₀).card := by
    have := Finset.card_insert_le ([] : List Bool) (RedSet ℓ M T₀ ∪ YellowSet ℓ M T₀)
    have := Finset.card_union_le (RedSet ℓ M T₀) (YellowSet ℓ M T₀)
    have := card_yellow_le ℓ M T₀ (by omega)
    have hdef : NG.card = (insert ([] : List Bool) (RedSet ℓ M T₀ ∪ YellowSet ℓ M T₀)).card := rfl
    omega
  calc (E.filter fun v => ¬CandE ℓ M T₀ T₁ v).card
      ≤ (NG.biUnion fun u => E.filter (Near ℓ u)).card := Finset.card_le_card hsub
    _ ≤ ∑ u ∈ NG, (E.filter (Near ℓ u)).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ NG, (2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2) :=
        Finset.sum_le_sum fun u _ => card_near ℓ u E
    _ = NG.card * (2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2) := by rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (1 + 2 * (RedSet ℓ M T₀).card) * (2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2) :=
        Nat.mul_le_mul_right _ hNG
    _ = _ := by ring

/- **The blow-up bound**: the blow-up distance is at most a constant times the red vertices
(plus one) plus twice the overlap set. -/
theorem blowupDist_le_red {n : ℕ} (M' : Finset (Fin n) → Prop) [DecidablePred M']
    {T₀ T₁ : UTree (Fin n)} (hL₀ : ∀ x : Fin n, x ∈ T₀.labels) (hL₁ : ∀ x : Fin n, x ∈ T₁.labels)
    (hnd₀ : T₀.labels.Nodup) (hpos₀ : ∀ w ∈ utreeEdgeLengths T₀, 0 < w)
    (hpos₁ : ∀ w ∈ utreeEdgeLengths T₁, 0 < w) (hℓ : 3 ≤ ℓ)
    (hMM : ∀ S, M' S → ∀ y ∈ S, ∀ z ∈ S,
      edist T₀ (uaddr T₀ y) (uaddr T₀ z) = edist T₁ (uaddr T₁ y) (uaddr T₁ z))
    (hE : (uaddrs T₁).length ≤ (uaddrs T₀).length) :
    blowupDist T₀ T₁ ≤ 2 * ((2 ^ (2 * ℓ + 1) + 2 * (ℓ + 3) + 2) *
      (1 + 2 * (RedSet ℓ M' T₀).card)) + 2 * (Opairs ℓ M' T₀ T₁).card := by
  classical
  have h1 := Nat.sInf_le (s := {B | BlowupLE T₀ T₁ B})
    (blowupLE_kept hL₀ hL₁ hnd₀ hpos₀ hpos₁ hℓ hMM)
  have h2 := card_notKept hL₀ hL₁ hnd₀ hpos₀ hpos₁ hℓ hMM hE
  have h3 := card_nonCand ℓ M' (T₁ := T₁) hL₀ hnd₀ hℓ
  unfold blowupDist
  omega

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
