/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# MINIMUM BROADCAST TIME belongs to NP

Source:
M. R. Garey and D. S. Johnson, *Computers and Intractability: A Guide to the
Theory of NP-Completeness*, W. H. Freeman (1979), problem [ND49] MINIMUM BROADCAST TIME
(not read; unverified);
P. J. Slater, E. J. Cockayne and S. T. Hedetniemi, "Information dissemination in trees", SIAM
Journal on Computing 10 (1981), 692-701, doi:10.1137/0210052 (not read; unverified).
-/
module

public import CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MINIMUM BROADCAST TIME belongs to NP

A certificate for an instance `(n, es, v0s, K)` is a list `T` of `n` triples `(v, t, p)` listing
every vertex `v < n` once together with its arrival time `t ≤ K` and, when `t > 0`, the caller
vertex `p` that informs `v` at step `t`. The check `check i T` asks that the instance is well
formed, that `T` has length `n` and covers `{0, …, n - 1}` without repeating any vertex, that
`t = 0` iff `v ∈ v0s`, that for every `t > 0` the pair `(p, v)` is an edge of `es` with `p`
informed strictly before `t`, and that no two distinct vertices informed at the same positive step
share a caller.

* `check_sound`: a passing certificate gives a well-formed feasible instance.
* `exists_schedule`, `check_complete`, `length_certificate_le`: every well-formed feasible
  instance has an accepted certificate with arrival times compressed to `{0, …, n}`. Every vertex
  is in `v0s` or is an endpoint of an edge in `es`, so `n ≤ |v0s| + 2 |es| ≤ N`, where `N` is
  the length of the canonical instance encoding. The certificate built from this schedule uses
  at most `N (10 N + 5)` bits.
* `polyCheck`: the check on decoded instances and certificates runs in polynomial time.
* `minimumBroadcastTime_mem_NP`: MINIMUM BROADCAST TIME belongs to NP.

Source: proof derived here from `CSLibExt.Complexity.NPComplete.MinimumBroadcastTimeDefs`.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

/-! ### The check on decoded instances -/

/-- A certificate lists `(v, t, p)` for each vertex `v`: its arrival time `t` and (when `t > 0`)
its caller `p`. -/
private abbrev Certificate := List (ℕ × ℕ × ℕ)

/-- The check of a certificate against a decoded instance. -/
private def check (i : MinimumBroadcastTimeInstance) (T : Certificate) : Bool :=
  letI : Decidable (WellFormed i) := by unfold WellFormed; infer_instance
  let (n, es, v0s, K) := i
  decide (WellFormed i) && decide (T.length = n) && decide (T.map Prod.fst).Nodup &&
    T.all (fun (v, t, p) => decide (v < n ∧ t ≤ K ∧ (t = 0 ↔ v ∈ v0s) ∧
      (t ≠ 0 → ((p, v) ∈ es ∨ (v, p) ∈ es) ∧ ∃ r ∈ T, r.1 = p ∧ r.2.1 < t))) &&
    T.all (fun (v, t, p) => T.all (fun (v', t', p') => decide
      (0 < t → t = t' → p = p' → v = v')))

attribute [local fun_prop] PolyRaw.le

private theorem polyCheck :
    PolyRaw (fun z : MinimumBroadcastTimeInstance × Certificate => check z.1 z.2) := by
  simp only [check, WellFormed, ← List.dedup_eq_self, List.decide_forall_mem,
    List.decide_exists_mem, Bool.decide_and, Bool.decide_or, iff_iff_implies_and_implies,
    imp_iff_not_or, ne_eq, decide_not]
  fun_prop

/-- **Soundness.** A passing certificate gives a well-formed feasible instance. -/
private theorem check_sound {i : MinimumBroadcastTimeInstance} {T : Certificate}
    (h : check i T = true) : WellFormed i ∧ MinimumBroadcastTimeFeasible i := by
  classical
  obtain ⟨n, es, v0s, K⟩ := i
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at h
  obtain ⟨⟨⟨⟨hWF, hTlen⟩, hTNd⟩, hEntry⟩, hCall⟩ := h
  have hesProp := hWF.1.2
  have hcov : ∀ v : Fin n, ∃ r ∈ T, r.1 = v.val := by
    have hsub : (T.map Prod.fst).toFinset ⊆ Finset.range n := by
      intro x hx
      rw [List.mem_toFinset, List.mem_map] at hx
      obtain ⟨r, hr, rfl⟩ := hx
      exact Finset.mem_range.mpr (hEntry r hr).1
    have hcard : (Finset.range n).card ≤ (T.map Prod.fst).toFinset.card := by
      rw [List.toFinset_card_of_nodup hTNd, List.length_map, hTlen, Finset.card_range]
    have heq := Finset.eq_of_subset_of_card_le hsub hcard
    intro v
    have hv : v.val ∈ (T.map Prod.fst).toFinset := heq ▸ Finset.mem_range.mpr v.isLt
    rw [List.mem_toFinset, List.mem_map] at hv
    exact hv
  let ent (v : Fin n) : ℕ × ℕ × ℕ := Classical.choose (hcov v)
  have hent_mem (v : Fin n) : ent v ∈ T := (Classical.choose_spec (hcov v)).1
  have hent_fst (v : Fin n) : (ent v).1 = v.val := (Classical.choose_spec (hcov v)).2
  let t (v : Fin n) : ℕ := (ent v).2.1
  let p (v : Fin n) : Fin n :=
    if hlt : (ent v).2.2 < n then ⟨(ent v).2.2, hlt⟩ else v
  have ht_le (v : Fin n) : t v ≤ K := (hEntry _ (hent_mem v)).2.1
  have ht_zero (v : Fin n) : t v = 0 ↔ v ∈ baseSet (n, es, v0s, K) := by
    simpa [t, baseSet, hent_fst v] using (hEntry _ (hent_mem v)).2.2.1
  have hstep_prop (v : Fin n) (hv : 0 < t v) :
      (Graph (n, es, v0s, K)).Adj (p v) v ∧ t (p v) < t v ∧ (p v).val = (ent v).2.2 := by
    have hvne : (ent v).2.1 ≠ 0 := by dsimp only [t] at hv; omega
    obtain ⟨hedge, r', hr', hr'fst, hr'lt⟩ := (hEntry _ (hent_mem v)).2.2.2 hvne
    have hp_lt : (ent v).2.2 < n := by
      rcases hedge with h1 | h2
      · exact (hesProp _ h1).1
      · exact (hesProp _ h2).2.1
    have hp_ne : (ent v).2.2 ≠ v.val := by
      rw [← hent_fst v]
      rcases hedge with h1 | h2
      · exact (hesProp _ h1).2.2.1
      · exact ((hesProp _ h2).2.2.1).symm
    have hp_val : (p v).val = (ent v).2.2 := by simp [p, hp_lt]
    have hreq : r' = ent (p v) :=
      List.inj_on_of_nodup_map hTNd hr' (hent_mem (p v)) (by rw [hr'fst, hent_fst, hp_val])
    have hadj : (Graph (n, es, v0s, K)).Adj (p v) v := by
      change p v ≠ v ∧ (((p v).val, v.val) ∈ es ∨ (v.val, (p v).val) ∈ es)
      refine ⟨fun heq => hp_ne (by rw [← hp_val, heq]), ?_⟩
      rw [hp_val, ← hent_fst v]
      exact hedge
    exact ⟨hadj, by simpa [t, hreq] using hr'lt, hp_val⟩
  refine ⟨hWF, fun j => {v : Fin n | t v ≤ j},
    fun j => {e : Sym2 (Fin n) | ∃ v : Fin n, t v = j ∧ e = s(p v, v)}, ?_, ?_, ?_⟩
  · ext v
    simp [ht_zero v]
  · ext v
    simp [ht_le v]
  · intro j hj hjK
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro e ⟨v, hv, rfl⟩
      exact (hstep_prop v (by omega)).1
    · rintro e ⟨v, hv, rfl⟩
      have hlt := (hstep_prop v (by omega)).2.1
      exact ⟨p v, v, rfl, by simp only [Set.mem_ofPred_eq]; omega,
        by simp only [Set.mem_ofPred_eq]; omega⟩
    · rintro e ⟨v, hv, rfl⟩ e' ⟨v', hv', rfl⟩ hne x hx hx'
      have hlt := (hstep_prop v (by omega)).2.1
      have hlt' := (hstep_prop v' (by omega)).2.1
      rw [Sym2.mem_iff] at hx hx'
      rcases hx with rfl | rfl <;> rcases hx' with hx' | hx'
      · have hpv := (hstep_prop v (by omega)).2.2
        have hpv' := (hstep_prop v' (by omega)).2.2
        have hveq : v.val = v'.val := by
          rw [← hent_fst v, ← hent_fst v']
          exact hCall _ (hent_mem v) _ (hent_mem v')
            (show 0 < (ent v).2.1 by dsimp only [t] at hv; omega)
            (show (ent v).2.1 = (ent v').2.1 by dsimp only [t] at hv hv'; omega)
            (by rw [← hpv, ← hpv', hx'])
        exact hne (by rw [Fin.ext hveq])
      · rw [hx'] at hlt; omega
      · rw [← hx'] at hlt'; omega
      · exact hne (by rw [hx'])
    · ext w
      simp only [Set.mem_ofPred_eq, Set.mem_union]
      constructor
      · intro hw
        by_cases hlt : t w ≤ j - 1
        · exact Or.inl hlt
        · exact Or.inr ⟨p w, w, by omega, rfl⟩
      · rintro (hw | ⟨u, v, hv, heq⟩)
        · omega
        · rw [Sym2.eq_iff] at heq
          rcases heq with ⟨-, rfl⟩ | ⟨rfl, rfl⟩
          · omega
          · have := (hstep_prop u (by omega)).2.1
            omega

/-! ### Completeness and certificate size -/

/-- A well-formed feasible instance admits a schedule with arrival times in `{0, …, n}`. -/
private theorem exists_schedule {i : MinimumBroadcastTimeInstance}
    (hf : MinimumBroadcastTimeFeasible i) :
    ∃ (t : Fin i.1 → ℕ) (p : Fin i.1 → Fin i.1),
      (∀ v, t v ≤ i.2.2.2) ∧ (∀ v, t v ≤ i.1) ∧ (∀ v, t v = 0 ↔ v ∈ baseSet i) ∧
      (∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v) ∧
      (∀ v v', 0 < t v → t v = t v' → p v = p v' → v = v') := by
  classical
  obtain ⟨V, E, hV0, hVK, hstep⟩ := hf
  have hex (v : Fin i.1) : ∃ j, j ≤ i.2.2.2 ∧ v ∈ V j := ⟨i.2.2.2, le_rfl, hVK ▸ Set.mem_univ v⟩
  let t₀ (v : Fin i.1) : ℕ := Nat.find (hex v)
  have ht₀_le (v : Fin i.1) : t₀ v ≤ i.2.2.2 := (Nat.find_spec (hex v)).1
  have ht₀_mem (v : Fin i.1) : v ∈ V (t₀ v) := (Nat.find_spec (hex v)).2
  have ht₀_min (v : Fin i.1) {j : ℕ} (hj : j < t₀ v) : v ∉ V j := fun hmem =>
    Nat.find_min (hex v) hj ⟨hj.le.trans (ht₀_le v), hmem⟩
  have ht₀_zero (v : Fin i.1) : t₀ v = 0 ↔ v ∈ baseSet i := by
    constructor
    · intro h0
      rw [← hV0, ← h0]
      exact ht₀_mem v
    · intro hv
      have hle : t₀ v ≤ 0 := Nat.find_min' (hex v) ⟨Nat.zero_le _, hV0 ▸ hv⟩
      omega
  have hcaller_ex (v : Fin i.1) (hv : 0 < t₀ v) : ∃ u : Fin i.1, s(u, v) ∈ E (t₀ v) := by
    obtain ⟨-, -, -, hVeq⟩ := hstep (t₀ v) hv (ht₀_le v)
    have hmem := ht₀_mem v
    rw [hVeq] at hmem
    rcases hmem with hprev | ⟨u, hu⟩
    · exact absurd hprev (ht₀_min v (by omega))
    · exact ⟨u, hu⟩
  let p (v : Fin i.1) : Fin i.1 :=
    if hv : 0 < t₀ v then Classical.choose (hcaller_ex v hv) else v
  have hp_edge (v : Fin i.1) (hv : 0 < t₀ v) : s(p v, v) ∈ E (t₀ v) := by
    simp only [p, hv, dite_true]
    exact Classical.choose_spec (hcaller_ex v hv)
  have hp_adj_lt (v : Fin i.1) (hv : 0 < t₀ v) :
      (Graph i).Adj (p v) v ∧ t₀ (p v) < t₀ v := by
    obtain ⟨hsub, hone, -, -⟩ := hstep (t₀ v) hv (ht₀_le v)
    have he := hp_edge v hv
    refine ⟨hsub he, ?_⟩
    obtain ⟨a, b, hab, ha, hb⟩ := hone _ he
    rw [Sym2.eq_iff] at hab
    have hvnot : v ∉ V (t₀ v - 1) := ht₀_min v (by omega)
    have hp_prev : p v ∈ V (t₀ v - 1) := by
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ha
      · exact absurd ha hvnot
    have hle : t₀ (p v) ≤ t₀ v - 1 :=
      Nat.find_min' (hex (p v)) ⟨(Nat.sub_le _ _).trans (ht₀_le v), hp_prev⟩
    omega
  have hp_inj (v v' : Fin i.1) (hv : 0 < t₀ v) (ht : t₀ v = t₀ v') (hp : p v = p v') : v = v' := by
    obtain ⟨-, -, hdisj, -⟩ := hstep (t₀ v) hv (ht₀_le v)
    have he := hp_edge v hv
    have he' : s(p v', v') ∈ E (t₀ v) := ht ▸ hp_edge v' (by omega)
    have hsame : s(p v, v) = s(p v', v') := by
      by_contra hne
      exact hdisj _ he _ he' hne (p v) (by simp) (by simp [hp])
    rw [Sym2.eq_iff] at hsame
    rcases hsame with ⟨-, rfl⟩ | ⟨h1, -⟩
    · rfl
    · have := (hp_adj_lt v hv).2
      rw [h1, ← ht] at this
      omega
  -- Compress the positive arrival times into `{1, …, n}`.
  let posVals : Finset ℕ := (Finset.univ.image t₀).filter (0 < ·)
  let t (v : Fin i.1) : ℕ := (posVals.filter (· ≤ t₀ v)).card
  have ht_zero (v : Fin i.1) : t v = 0 ↔ t₀ v = 0 := by
    constructor
    · intro h0
      by_contra hne
      have hmem : t₀ v ∈ posVals.filter (· ≤ t₀ v) := by
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨⟨v, rfl⟩, by omega⟩, le_rfl⟩
      have hpos : 0 < t v := Finset.card_pos.mpr ⟨t₀ v, hmem⟩
      omega
    · intro h0
      have hemp : posVals.filter (· ≤ t₀ v) = ∅ := by
        ext m
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, h0,
          Nat.le_zero, Finset.notMem_empty, iff_false, not_and]
        rintro ⟨-, hpos⟩ hm
        omega
      simp [t, hemp]
  have ht_le_t₀ (v : Fin i.1) : t v ≤ t₀ v := by
    have hsub : posVals.filter (· ≤ t₀ v) ⊆ Finset.Icc 1 (t₀ v) := by
      intro m hm
      simp only [posVals, Finset.mem_filter] at hm
      exact Finset.mem_Icc.mpr ⟨hm.1.2, hm.2⟩
    calc t v ≤ (Finset.Icc 1 (t₀ v)).card := Finset.card_le_card hsub
      _ = t₀ v := by simp
  have ht_le_n (v : Fin i.1) : t v ≤ i.1 := by
    calc t v ≤ posVals.card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ.image t₀).card := Finset.card_le_card (Finset.filter_subset _ _)
      _ ≤ (Finset.univ : Finset (Fin i.1)).card := Finset.card_image_le
      _ = i.1 := by simp
  have ht_lt {u v : Fin i.1} (h : t₀ u < t₀ v) : t u < t v := by
    apply Finset.card_lt_card
    rw [Finset.ssubset_iff_subset_ne]
    refine ⟨fun m hm => ?_, fun heq => ?_⟩
    · simp only [Finset.mem_filter] at hm ⊢
      exact ⟨hm.1, hm.2.trans h.le⟩
    · have hmem : t₀ v ∈ posVals.filter (· ≤ t₀ v) := by
        simp only [posVals, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
        exact ⟨⟨⟨v, rfl⟩, by omega⟩, le_rfl⟩
      rw [← heq, Finset.mem_filter] at hmem
      omega
  refine ⟨t, p, fun v => (ht_le_t₀ v).trans (ht₀_le v), ht_le_n,
    fun v => (ht_zero v).trans (ht₀_zero v), ?_, ?_⟩
  · intro v hv
    have hv₀ : 0 < t₀ v := by
      by_contra h0
      have := (ht_zero v).mpr (by omega)
      omega
    exact ⟨(hp_adj_lt v hv₀).1, ht_lt (hp_adj_lt v hv₀).2⟩
  · intro v v' hv ht hp
    have hv₀ : 0 < t₀ v := by
      by_contra h0
      have := (ht_zero v).mpr (by omega)
      omega
    have ht₀_eq : t₀ v = t₀ v' := by
      rcases lt_trichotomy (t₀ v) (t₀ v') with hlt | heq | hgt
      · exact absurd (ht_lt hlt) (by omega)
      · exact heq
      · exact absurd (ht_lt hgt) (by omega)
    exact hp_inj v v' hv₀ ht₀_eq hp

private theorem check_complete {i : MinimumBroadcastTimeInstance} (hw : WellFormed i)
    {t : Fin i.1 → ℕ} {p : Fin i.1 → Fin i.1}
    (htK : ∀ v, t v ≤ i.2.2.2) (ht0 : ∀ v, t v = 0 ↔ v ∈ baseSet i)
    (hstep : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v)
    (hinj : ∀ v v', 0 < t v → t v = t v' → p v = p v' → v = v') :
    check i (List.ofFn fun v : Fin i.1 => (v.val, t v, if 0 < t v then (p v).val else 0)) =
      true := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.forall_mem_ofFn_iff]
  refine ⟨⟨⟨⟨hw, by simp⟩, ?_⟩, ?_⟩, ?_⟩
  · rw [List.map_ofFn, List.nodup_ofFn]
    exact Fin.val_injective
  · intro v
    refine ⟨v.isLt, htK v, ht0 v, fun hne => ?_⟩
    have hpos : 0 < t v := Nat.pos_of_ne_zero hne
    obtain ⟨hadj, hlt⟩ := hstep v hpos
    simp only [hpos, ↓reduceIte]
    exact ⟨hadj.2, _, List.mem_ofFn.mpr ⟨p v, rfl⟩, rfl, hlt⟩
  · intro v v' hpos ht hp
    have hpos' : 0 < t v' := ht ▸ hpos
    simp only [hpos, hpos', ↓reduceIte] at hp
    exact congrArg Fin.val (hinj v v' hpos ht (Fin.ext hp))

/-- If arrival times are at most the vertex count, are zero exactly on the base set, and
positive arrivals have an earlier adjacent caller, the schedule yields a list of triples whose
encoding uses at most `N (10 N + 5)` bits for an instance of canonical encoding length `N`. -/
private theorem length_certificate_le {i : MinimumBroadcastTimeInstance}
    {t : Fin i.1 → ℕ} {p : Fin i.1 → Fin i.1}
    (htn : ∀ v, t v ≤ i.1) (ht0 : ∀ v, t v = 0 ↔ v ∈ baseSet i)
    (hstep : ∀ v, 0 < t v → (Graph i).Adj (p v) v ∧ t (p v) < t v) :
    (bitEncode (List.ofFn fun v : Fin i.1 =>
      (v.val, t v, if 0 < t v then (p v).val else 0))).length ≤
        (bitEncode i).length * (10 * (bitEncode i).length + 5) := by
  obtain ⟨n, es, v0s, K⟩ := i
  have hn_bound : n ≤ v0s.length + 2 * es.length := by
    have hsub : Finset.range n ⊆
        v0s.toFinset ∪ (es.map Prod.fst).toFinset ∪ (es.map Prod.snd).toFinset := by
      intro k hk
      let v : Fin n := ⟨k, Finset.mem_range.mp hk⟩
      by_cases h0 : t v = 0
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (List.mem_toFinset.mpr ((ht0 v).mp h0)))
      · obtain ⟨hadj, -⟩ := hstep v (by omega)
        rcases hadj.2 with h1 | h2
        · exact Finset.mem_union_right _ (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h1, rfl⟩))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _
            (List.mem_toFinset.mpr (List.mem_map.mpr ⟨_, h2, rfl⟩)))
    have hcard := Finset.card_le_card hsub
    have h1 := List.toFinset_card_le v0s
    have h2 := List.toFinset_card_le (es.map Prod.fst)
    have h3 := List.toFinset_card_le (es.map Prod.snd)
    have hu1 := Finset.card_union_le (v0s.toFinset ∪ (es.map Prod.fst).toFinset)
      (es.map Prod.snd).toFinset
    have hu2 := Finset.card_union_le v0s.toFinset (es.map Prod.fst).toFinset
    simp only [Finset.card_range, List.length_map] at hcard h2 h3
    omega
  refine (PolyRaw.length_encode_list_le _ (5 * n.size + 2) ?_).trans ?_
  · intro r hr
    obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hr
    have hv : v.val.size ≤ n.size := Nat.size_le_size v.isLt.le
    have ht : (t v).size ≤ n.size := Nat.size_le_size (htn v)
    have hp : (if 0 < t v then (p v).val else 0).size ≤ n.size := by
      apply Nat.size_le_size
      split
      · exact (p v).isLt.le
      · exact Nat.zero_le _
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    omega
  · rw [List.length_ofFn]
    have hes := PolyRaw.length_le_encode_list es
    have hv0 := PolyRaw.length_le_encode_list v0s
    simp only [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
    exact Nat.mul_le_mul (by omega) (by omega)

/-- **MINIMUM BROADCAST TIME belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem minimumBroadcastTime_mem_NP :
    minimumBroadcastTimeDec ∈ Cslib.Complexity.NP := by
  refine mem_NP_of_polyRaw (P := fun i => WellFormed i ∧ MinimumBroadcastTimeFeasible i)
    ?_ ?_ ?_ ?_ ?_ polyCheck (fun _ _ => check_sound)
    (Polynomial.X * (Polynomial.C 10 * Polynomial.X + Polynomial.C 5)) ?_
  · exact polyCanonical_prod polyCanonical_nat (polyCanonical_prod
      (polyCanonical_list (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
      (polyCanonical_prod (polyCanonical_list polyCanonical_nat) polyCanonical_nat))
  · exact polyDecodable_prod polyDecodable_nat (polyDecodable_prod
      (polyDecodable_list (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
      (polyDecodable_prod (polyDecodable_list polyDecodable_nat) polyDecodable_nat))
  · exact polyCanonical_list (polyCanonical_prod polyCanonical_nat
      (polyCanonical_prod polyCanonical_nat polyCanonical_nat))
  · exact polyDecodable_list (polyDecodable_prod polyDecodable_nat
      (polyDecodable_prod polyDecodable_nat polyDecodable_nat))
  · intro x
    cases hx : bitDecode (α := MinimumBroadcastTimeInstance) x <;>
      simp [minimumBroadcastTimeDec, hx]
  · rintro i ⟨hw, hf⟩
    obtain ⟨t, p, htK, htn, ht0, hstep, hinj⟩ := exists_schedule hf
    refine ⟨_, check_complete hw htK ht0 hstep hinj, ?_⟩
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, Polynomial.eval_X]
    exact length_certificate_le htn ht0 hstep

end MetaMathlibExt.Complexity.NPComplete.MinimumBroadcastTime
