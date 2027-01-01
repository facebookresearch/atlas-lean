/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Phylogenetics.KestenStigumMaxLikelihood.CaseOne

/-!
# Maximal clusters by their roots

The cluster root of a leaf is its shortest ancestor, on an `ℓ`-level or the leaf itself, whose
green-pruned subtree holds the leaf. Two leaves have the same cluster root exactly when one lies in
the pruned subtree at the other's root, so the pruned subtrees at the cluster roots partition the
leaves. A cluster holds no leaf below the root of a cluster strictly below its own root; hence
no edge separates two leaves of one cluster and two leaves of another.
-/

@[expose] public section

namespace WantedExt.Biology.KestenStigumMaxLikelihoodWanted

open MathlibExt.Biology.Phylogenetics.BalancedMinimumEvolution

variable {X : Type*} [DecidableEq X] (ℓ : ℕ) (M : Finset X → Prop) [DecidablePred M]

variable (T : UTree X)

/- `u` can be the cluster root of the leaf `a`: an ancestor of `a` on an `ℓ`-level (or `a`
itself) whose pruned subtree holds `a`. -/
def CRootFor (a : X) (u : List Bool) : Prop :=
  u ≠ [] ∧ u <+: uaddr T a ∧ (u.length % ℓ = 0 ∨ u = uaddr T a) ∧
    ∃ P, gpA ℓ M T u = some P ∧ a ∈ P.labels

variable {T} (hL : ∀ x : X, x ∈ T.labels)

include hL in
theorem crootFor_self (a : X) : CRootFor ℓ M T a (uaddr T a) := by
  refine ⟨ne_nil_of_usub (usub_uaddr (hL a)), List.prefix_refl _, Or.inr rfl, .leaf a, ?_, ?_⟩
  · simp [gpA, usub_uaddr (hL a), gp]
  · simp [RTreeU.labels, RTreeU.leaves]

include hL in
theorem exists_crootFor (a : X) : ∃ n, CRootFor ℓ M T a ((uaddr T a).take n) :=
  ⟨(uaddr T a).length, by rw [List.take_length]; exact crootFor_self ℓ M hL a⟩

variable (T) in
open Classical in
/- The **cluster root** of a leaf. -/
noncomputable def croot (a : X) : List Bool :=
  if h : ∃ n, CRootFor ℓ M T a ((uaddr T a).take n) then (uaddr T a).take (Nat.find h)
  else uaddr T a

include hL in
theorem croot_spec (a : X) : CRootFor ℓ M T a (croot ℓ M T a) := by
  classical
  have h := exists_crootFor ℓ M hL a
  simp only [croot, dite_eq_left h]
  exact Nat.find_spec h

include hL in
/- The cluster root is the shortest possible one. -/
theorem croot_le {a : X} {u : List Bool} (hu : CRootFor ℓ M T a u) :
    croot ℓ M T a <+: u := by
  classical
  have h := exists_crootFor ℓ M hL a
  have hu' : CRootFor ℓ M T a ((uaddr T a).take u.length) := by
    rwa [← List.prefix_iff_eq_take.mp hu.2.1]
  have hle : Nat.find h ≤ u.length := Nat.find_min' h hu'
  simp only [croot, dite_eq_left h]
  rw [List.prefix_iff_eq_take.mp hu.2.1]
  exact List.prefix_of_prefix_length_le (List.take_prefix _ _) (List.take_prefix _ _)
    (by simp only [List.length_take]; omega)

variable (hnd : T.labels.Nodup)

include hL hnd in
/- **Leaves of a cluster share its root.** -/
theorem croot_of_mem (hℓ : 1 ≤ ℓ) {a a' : X} {P : RTreeU X}
    (hP : gpA ℓ M T (croot ℓ M T a) = some P) (ha' : a' ∈ P.labels) :
    croot ℓ M T a' = croot ℓ M T a := by
  set c := croot ℓ M T a with hc
  obtain ⟨hc0, hca, hcl, P₀, hP₀, haP₀⟩ := croot_spec ℓ M hL a
  rw [← hc] at hc0 hca hcl hP₀
  rw [hP] at hP₀; cases hP₀
  have hca' : c <+: uaddr T a' := (gpA_labels_below ℓ M hnd hP ha').2
  have hcl' : c.length % ℓ = 0 ∨ c = uaddr T a' := by
    rcases hcl with h | h
    · exact Or.inl h
    · right
      have e := h ▸ hP
      rw [show gpA ℓ M T (uaddr T a) = some (.leaf a) by simp [gpA, usub_uaddr (hL a), gp]] at e
      cases e
      simp only [RTreeU.labels, RTreeU.leaves, List.map_cons, List.map_nil, List.mem_cons,
          List.not_mem_nil, or_false] at ha'; rw [ha']; exact h
  have h1 : croot ℓ M T a' <+: c := croot_le ℓ M hL ⟨hc0, hca', hcl', P, hP, ha'⟩
  -- the root of `a'` qualifies for `a`
  obtain ⟨hc0', hca'', hcl'', P', hP', haP'⟩ := croot_spec ℓ M hL a'
  obtain ⟨tc, htc, -⟩ := gpA_usub ℓ M hP
  rcases hcl'' with hlev | hleaf
  · obtain ⟨s, hs⟩ := id h1
    obtain ⟨Q, hQ, -, hsub⟩ := gpA_desc ℓ M hℓ hnd s hP' haP' (by rw [hs]; exact hca')
    rw [hs, hP] at hQ; cases hQ
    have h2 : c <+: croot ℓ M T a' :=
      croot_le ℓ M hL ⟨hc0', h1.trans hca, Or.inl hlev, P', hP', hsub a haP₀⟩
    exact h1.eq_of_length (le_antisymm h1.length_le h2.length_le)
  · have hl := hleaf ▸ usub_uaddr (hL a') (T := T)
    exact (eq_of_leaf_prefix hl h1 (by rw [htc]; rfl)).symm

include hL hnd in
/- **A cluster holds no leaf below the root of a cluster strictly below its root.** -/
theorem not_below_croot (hℓ : 1 ≤ ℓ) {a b : X} {P : RTreeU X}
    (hP : gpA ℓ M T (croot ℓ M T a) = some P) (hab : croot ℓ M T a <+: croot ℓ M T b)
    (hne : croot ℓ M T a ≠ croot ℓ M T b) {x : X} (hx : x ∈ P.labels) :
    ¬croot ℓ M T b <+: uaddr T x := by
  intro hbx
  have hab' := hab
  obtain ⟨s, hs⟩ := hab
  obtain ⟨Q, hQ, -, hsub⟩ := gpA_desc ℓ M hℓ hnd s hP hx (by rw [hs]; exact hbx)
  rw [hs] at hQ
  obtain ⟨-, hbb, hbl, Q', hQ', hbQ'⟩ := croot_spec ℓ M hL b
  rw [hQ] at hQ'; cases hQ'
  obtain ⟨ha0, haa, hal, P', hP', -⟩ := croot_spec ℓ M hL a
  rw [hP] at hP'; cases hP'
  -- the root of `a` qualifies for `b`
  have hlev : (croot ℓ M T a).length % ℓ = 0 ∨ croot ℓ M T a = uaddr T b := by
    rcases hal with h | h
    · exact Or.inl h
    · exfalso
      have hl := h ▸ usub_uaddr (hL a) (T := T)
      obtain ⟨tb, htb, -⟩ := gpA_usub ℓ M hQ
      have := eq_of_leaf_prefix hl (⟨s, hs⟩ : croot ℓ M T a <+: croot ℓ M T b) (by rw [htb]; rfl)
      exact hne this.symm
  have := croot_le ℓ M hL ⟨ha0, hab'.trans hbb, hlev, P, hP, hsub b hbQ'⟩
  exact hne (hab'.eq_of_length (le_antisymm hab'.length_le this.length_le))

variable (T) in
/- The leaves of the cluster of `a`. -/
noncomputable def clLeaves (a : X) : Finset X :=
  (gpA ℓ M T (croot ℓ M T a)).elim ∅ fun P => P.labels.toFinset

include hL in
theorem clLeaves_spec (a : X) : ∃ P, gpA ℓ M T (croot ℓ M T a) = some P ∧
    clLeaves ℓ M T a = P.labels.toFinset ∧ a ∈ P.labels := by
  obtain ⟨-, -, -, P, hP, haP⟩ := croot_spec ℓ M hL a
  exact ⟨P, hP, by simp [clLeaves, hP], haP⟩

omit [DecidableEq X] [DecidablePred M] in
theorem prefix_of_sep {c X X' e : List Bool} (hc0 : c ≠ []) (hX : c <+: X) (hX' : c <+: X')
    (h : ¬(e ∈ ancE X ↔ e ∈ ancE X')) : c <+: e ∧ c ≠ e ∧ (e <+: X ∨ e <+: X') := by
  have key : ∀ {Y Y' : List Bool}, c <+: Y → c <+: Y' → e ∈ ancE Y → e ∉ ancE Y' →
      c <+: e ∧ c ≠ e ∧ e <+: Y := by
    intro Y Y' hY hY' he he'
    have hY0 : Y ≠ [] := by rintro rfl; simp [ancE] at he
    obtain ⟨heY, n0, n1⟩ := (mem_ancE_iff hY0).mp he
    rcases prefix_or_prefix heY hY with k | k
    · exact absurd (ancE_subset_of_prefix' hY' ((mem_ancE_iff hc0).mpr ⟨k, n0, n1⟩)) he'
    · refine ⟨k, fun hce => ?_, heY⟩
      subst hce
      exact he' (ancE_subset_of_prefix' hY' ((mem_ancE_iff hc0).mpr ⟨List.prefix_refl _, n0, n1⟩))
  by_cases he : e ∈ ancE X
  · have he' : e ∉ ancE X' := fun h' => h ⟨fun _ => h', fun _ => he⟩
    obtain ⟨k1, k2, k3⟩ := key hX hX' he he'
    exact ⟨k1, k2, Or.inl k3⟩
  · have he' : e ∈ ancE X' := by
      by_contra h'; exact h ⟨fun h'' => absurd h'' he, fun h'' => absurd h'' h'⟩
    obtain ⟨k1, k2, k3⟩ := key hX' hX he' he
    exact ⟨k1, k2, Or.inr k3⟩

include hL hnd in
/- **No edge of `T` separates two leaves of one cluster and two leaves of another.** -/
theorem splitDisj_clusters (hℓ : 1 ≤ ℓ) {a b : X} (hne : croot ℓ M T a ≠ croot ℓ M T b) :
    SplitDisj ((clLeaves ℓ M T a).image (uaddr T)) ((clLeaves ℓ M T b).image (uaddr T)) := by
  obtain ⟨P, hP, hPa, -⟩ := clLeaves_spec ℓ M hL a
  obtain ⟨Q, hQ, hQb, -⟩ := clLeaves_spec ℓ M hL b
  intro e X hX X' hX' Z hZ Z' hZ'
  by_contra hall
  rw [not_or] at hall
  obtain ⟨h1, h2⟩ := hall
  rw [hPa] at hX hX'
  rw [hQb] at hZ hZ'
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hX
  obtain ⟨x', hx', rfl⟩ := Finset.mem_image.mp hX'
  obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hZ
  obtain ⟨z', hz', rfl⟩ := Finset.mem_image.mp hZ'
  rw [List.mem_toFinset] at hx hx' hz hz'
  have ca0 := (croot_spec ℓ M hL a).1
  have cb0 := (croot_spec ℓ M hL b).1
  obtain ⟨ka1, -, ka3⟩ := prefix_of_sep ca0 (gpA_labels_below ℓ M hnd hP hx).2
    (gpA_labels_below ℓ M hnd hP hx').2 (fun h => h1 h)
  obtain ⟨kb1, -, kb3⟩ := prefix_of_sep cb0 (gpA_labels_below ℓ M hnd hQ hz).2
    (gpA_labels_below ℓ M hnd hQ hz').2 (fun h => h2 h)
  rcases prefix_or_prefix ka1 kb1 with k | k
  · -- the root of `a` is above that of `b`: a leaf of `a`'s cluster lies below `b`'s root
    rcases ka3 with k3 | k3
    · exact not_below_croot ℓ M hL hnd hℓ hP k hne hx (kb1.trans k3)
    · exact not_below_croot ℓ M hL hnd hℓ hP k hne hx' (kb1.trans k3)
  · rcases kb3 with k3 | k3
    · exact not_below_croot ℓ M hL hnd hℓ hQ k (Ne.symm hne) hz (ka1.trans k3)
    · exact not_below_croot ℓ M hL hnd hℓ hQ k (Ne.symm hne) hz' (ka1.trans k3)

include hL hnd in
/- **The shape of a cluster at its root**: a leaf, or a green `ℓ`-vertex whose pruned subtree
has leaves below both children; in both cases its root is on an `ℓ`-level or a leaf. -/
theorem croot_shape (hℓ : 3 ≤ ℓ) (a : X) :
    ∃ C, gpA ℓ M T (croot ℓ M T a) = some C ∧ a ∈ C.labels ∧
      (((∃ z, C = .leaf z ∧ croot ℓ M T a = uaddr T z)) ∨
        ((croot ℓ M T a).length % ℓ = 0 ∧ 2 ^ ℓ - 1 ≤ cnt C ℓ ∧ M C.labels.toFinset ∧
          ∀ b, ∃ x ∈ C.labels, croot ℓ M T a ++ [b] <+: uaddr T x)) := by
  have hℓ1 : 1 ≤ ℓ := by omega
  obtain ⟨-, -, hcl, C, hC, haC⟩ := croot_spec ℓ M hL a
  refine ⟨C, hC, haC, ?_⟩
  obtain ⟨t, ht, -⟩ := gpA_usub ℓ M hC
  rcases t with y | ⟨a', l, c', r⟩
  · left
    rcases C with z | ⟨w, V⟩ | ⟨a'', V0, b'', V1⟩
    · exact ⟨z, rfl, (gpA_leaf ℓ M hnd hC).symm⟩
    · simp [gpA, ht, gp] at hC
    · simp [gpA, ht, gp] at hC
  · right
    have hlev : (croot ℓ M T a).length % ℓ = 0 := by
      rcases hcl with h | h
      · exact h
      · exfalso; rw [h, usub_uaddr (hL a)] at ht; cases ht
    obtain ⟨hg, hm⟩ := gpA_green ℓ M hℓ1 hC hlev ht
    refine ⟨hlev, hg, hm, fun b => ?_⟩
    rcases C with z | ⟨w, V⟩ | ⟨a'', V0, b'', V1⟩
    · exfalso
      have e := gpA_leaf ℓ M hnd hC
      rw [← e, usub_uaddr (hL z)] at ht; cases ht
    · exfalso
      have h1 := cnt_le_pow V (ℓ - 1)
      obtain ⟨k, hk⟩ : ∃ k, ℓ = k + 1 := ⟨ℓ - 1, by omega⟩
      rw [hk] at hg h1; simp only [cnt, Nat.add_sub_cancel] at hg h1
      have : 4 ≤ 2 ^ (k + 1) := by
        calc 4 = 2 ^ 2 := by norm_num
          _ ≤ 2 ^ (k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_succ] at hg this; omega
    · exact node_children ℓ M hℓ1 hnd hC b

end WantedExt.Biology.KestenStigumMaxLikelihoodWanted
