/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPathsDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP

MAXIMUM LENGTH-BOUNDED DISJOINT PATHS asks, for a graph $G = (V, E)$ with two distinct vertices $s$
and $t$ and positive integers $J, K \le |V|$, whether $G$ has $J$ different paths from $s$ to $t$
that pairwise share no vertex other than $s$ and $t$, each with at most $K$ edges. This file proves
that the problem belongs to NP.

## Main results

* `maximumLengthBoundedDisjointPaths_mem_NP`: MAXIMUM LENGTH-BOUNDED DISJOINT PATHS is in NP.
-/

namespace MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding FrameLoop

private abbrev Inst := MaximumLengthBoundedDisjointPathsInstance

-- A certificate has one row per path, listing the inner vertices of the path in order.

/-- A row lists the inner vertices of a walk from `s` to `t` with at most `K` edges that does not
return to `s` or `t`; consecutive vertices are joined by an entry of the edge list, in either
orientation. -/
private def RowOk (E : List (ℕ × ℕ)) (s t K : ℕ) (r : List ℕ) : Prop :=
  r.length < K ∧ s ∉ r ∧ t ∉ r ∧ (s :: (r ++ [t])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E

private instance (E : List (ℕ × ℕ)) (s t K : ℕ) (r : List ℕ) : Decidable (RowOk E s t K r) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

/-- The certificate conditions: `J` rows, no vertex in two places, only the first row may be
empty, and every row is a valid list of inner vertices. -/
private def Fits (i : Inst) (C : List (List ℕ)) : Prop :=
  C.length = i.2.2.2.2.1 ∧ C.flatten.Nodup ∧ (∀ r ∈ C.tail, r ≠ []) ∧
    ∀ r ∈ C, RowOk i.2.1 i.2.2.1 i.2.2.2.1 i.2.2.2.2.2 r

/-! ### Rows and paths -/

section Paths

variable {n : ℕ} {E : List (ℕ × ℕ)}

private theorem joined_adj (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) {u : Fin n} {b : ℕ}
    (h : (u.val, b) ∈ E ∨ (b, u.val) ∈ E) :
    ∃ hb : b < n, (Cslib.Complexity.Karp.edgeGraph n E).Adj u ⟨b, hb⟩ := by
  rcases h with h | h
  · obtain ⟨-, hb, hne⟩ := hE _ h
    exact ⟨hb, (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => hne (congrArg Fin.val e), Or.inl h⟩⟩
  · obtain ⟨hb, -, hne⟩ := hE _ h
    exact ⟨hb, (SimpleGraph.fromRel_adj _ _ _).mpr
      ⟨fun e => hne (congrArg Fin.val e).symm, Or.inr h⟩⟩

private theorem walk_of_isChain (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2) (v : Fin n) :
    ∀ (r : List ℕ) (u : Fin n),
      ((u.val :: (r ++ [v.val])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) →
      ∃ w : (Cslib.Complexity.Karp.edgeGraph n E).Walk u v,
        w.support.map Fin.val = u.val :: (r ++ [v.val])
  | [], u, h => by
    obtain ⟨hb, hadj⟩ := joined_adj hE
      ((List.isChain_pair (R := fun a b : ℕ => (a, b) ∈ E ∨ (b, a) ∈ E)).mp h)
    exact ⟨.cons hadj .nil, rfl⟩
  | a :: r, u, h => by
    obtain ⟨hj, hr⟩ := List.isChain_cons_cons.mp h
    obtain ⟨ha, hadj⟩ := joined_adj hE hj
    obtain ⟨w, hw⟩ := walk_of_isChain hE v r ⟨a, ha⟩ hr
    exact ⟨.cons hadj w, by rw [SimpleGraph.Walk.support_cons, List.map_cons, hw]; rfl⟩

end Paths

/-- A certificate that passes the checks yields the required family of paths. -/
private theorem feasible_of_fits {i : Inst} (hw : WellFormed i) {C : List (List ℕ)}
    (hc : Fits i C) : MaximumLengthBoundedDisjointPathsFeasible i := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨⟨-, hE⟩, hs, ht, hst, -⟩ := hw
  obtain ⟨hlen, hnd, htail, hrows⟩ := hc
  change C.length = J at hlen
  replace hrows : ∀ r ∈ C, RowOk E s t K r := hrows
  subst hlen
  have hE' : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 := fun e he =>
    ⟨(hE e he).1, (hE e he).2.1, (hE e he).2.2.1⟩
  obtain ⟨hnodup, hdisj⟩ := List.nodup_flatten.mp hnd
  have sep {j k : Fin C.length} (hne : j ≠ k) : (C.get j).Disjoint (C.get k) := by
    rcases lt_or_gt_of_ne hne with h | h
    · exact hdisj.rel_get_of_lt h
    · exact (hdisj.rel_get_of_lt h).symm
  have later {j : Fin C.length} (hj : j.val ≠ 0) : C.get j ∈ C.tail := by
    have hlt : j.val - 1 < C.tail.length := by rw [List.length_tail]; omega
    have heq : C.tail[j.val - 1] = C.get j := by
      rw [List.getElem_tail, List.get_eq_getElem]
      congr 1
      omega
    exact heq ▸ List.getElem_mem hlt
  choose W hW using fun j : Fin C.length =>
    walk_of_isChain hE' ⟨t, ht⟩ (C.get j) ⟨s, hs⟩ (hrows _ (C.get_mem j)).2.2.2
  have hpath (j : Fin C.length) : (W j).IsPath := by
    obtain ⟨-, hsr, htr, -⟩ := hrows _ (C.get_mem j)
    apply SimpleGraph.Walk.IsPath.mk'
    apply List.Nodup.of_map Fin.val
    rw [hW j, List.nodup_cons, List.mem_append, List.mem_singleton, List.nodup_append]
    refine ⟨fun h => h.elim hsr hst, hnodup _ (C.get_mem j), List.nodup_singleton t, ?_⟩
    intro a ha b hb hab
    rw [List.mem_singleton.mp hb] at hab
    exact htr (by rw [← show a = t from hab]; exact ha)
  have hrow (j : Fin C.length) : C.get j = ((W j).support.map Fin.val).tail.dropLast := by
    rw [hW j, List.tail_cons, List.dropLast_concat]
  have hmem (j : Fin C.length) {y : Fin n} (hy : y ∈ (W j).support) :
      y.val = s ∨ y.val = t ∨ y.val ∈ C.get j := by
    have hy' := List.mem_map_of_mem (f := Fin.val) hy
    rw [hW j] at hy'
    simp only [List.mem_cons, List.mem_append] at hy'
    tauto
  refine ⟨hs, ht, fun j => ⟨W j, hpath j⟩, ?_, ?_, ?_⟩
  · intro j k hjk
    have hr : C.get j = C.get k := by
      rw [hrow j, hrow k, show W j = W k from congrArg Subtype.val hjk]
    by_contra hne
    have hnil : C.get j = [] := List.eq_nil_iff_forall_not_mem.mpr fun a ha =>
      sep hne ha (hr ▸ ha)
    by_cases hj : j.val = 0
    · have hk : k.val ≠ 0 := fun hk => hne (Fin.ext (hj.trans hk.symm))
      exact htail _ (later hk) (hr ▸ hnil)
    · exact htail _ (later hj) hnil
  · intro j k hne y hy hy'
    rcases hmem j hy with h | h | h
    · exact Or.inl (Fin.ext h)
    · exact Or.inr (Fin.ext h)
    rcases hmem k hy' with h' | h' | h'
    · exact Or.inl (Fin.ext h')
    · exact Or.inr (Fin.ext h')
    exact (sep hne h h').elim
  · intro j
    have hl := congrArg List.length (hW j)
    simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
      List.length_append, List.length_nil] at hl
    have hk := (hrows _ (C.get_mem j)).1
    change (W j).length ≤ K
    omega

/-- The inner vertices of the paths of a yes-instance form a certificate, once an empty row (a
path along the edge `{s, t}`) is moved to the front. -/
private theorem fits_of_feasible {i : Inst} (hw : WellFormed i)
    (hf : MaximumLengthBoundedDisjointPathsFeasible i) : ∃ C : List (List ℕ), Fits i C := by
  obtain ⟨n, E, s, t, J, K⟩ := i
  obtain ⟨-, -, -, hst, -⟩ := hw
  obtain ⟨hs, ht, P, hinj, hdisj, hlen⟩ := hf
  let row (j : Fin J) : List ℕ := (P j).val.support.tail.dropLast.map Fin.val
  have hshape (j : Fin J) : (P j).val.support.map Fin.val = s :: (row j ++ [t]) := by
    have hne : (P j).val.support.tail ≠ [] := by
      intro h
      have h2 := congrArg List.length h
      rw [List.length_tail, SimpleGraph.Walk.length_support] at h2
      exact hst (congrArg Fin.val (SimpleGraph.Walk.eq_of_length_eq_zero (by simpa using h2)))
    have h := List.dropLast_append_getLast hne
    rw [List.getLast_tail, SimpleGraph.Walk.getLast_support] at h
    rw [← SimpleGraph.Walk.cons_tail_support, ← h, List.map_cons, List.map_append]
    rfl
  have hnd (j : Fin J) : (s :: (row j ++ [t])).Nodup := by
    rw [← hshape j]
    exact (P j).property.support_nodup.map Fin.val_injective
  have hrowok (j : Fin J) : RowOk E s t K (row j) := by
    have hn := hnd j
    rw [List.nodup_cons, List.mem_append, not_or, List.nodup_append] at hn
    refine ⟨?_, hn.1.1, fun h => hn.2.2.2 t h t (List.mem_singleton_self t) rfl, ?_⟩
    · have hl := congrArg List.length (hshape j)
      simp only [List.length_map, SimpleGraph.Walk.length_support, List.length_cons,
        List.length_append, List.length_nil] at hl
      have hk : (P j).val.length ≤ K := hlen j
      omega
    · rw [← hshape j]
      exact List.isChain_map_of_isChain Fin.val (fun _ _ h => h.2) (P j).val.isChain_adj_support
  have hsep {j k : Fin J} (hne : j ≠ k) : (row j).Disjoint (row k) := by
    intro a hj hk
    have has : a ≠ s := (hrowok j).2.1 ∘ (· ▸ hj)
    have hat : a ≠ t := (hrowok j).2.2.1 ∘ (· ▸ hj)
    have hmj : a ∈ (P j).val.support.map Fin.val := by rw [hshape j]; simp [hj]
    have hmk : a ∈ (P k).val.support.map Fin.val := by rw [hshape k]; simp [hk]
    obtain ⟨x, hxj, rfl⟩ := List.mem_map.mp hmj
    obtain ⟨y, hyk, hyx⟩ := List.mem_map.mp hmk
    obtain rfl : y = x := Fin.ext hyx
    rcases hdisj j k hne y hxj hyk with h | h
    · exact has (congrArg Fin.val h)
    · exact hat (congrArg Fin.val h)
  have hone {j k : Fin J} (hj : row j = []) (hk : row k = []) : j = k := by
    apply hinj
    apply Subtype.ext
    apply SimpleGraph.Walk.ext_support
    apply List.map_injective_iff.mpr Fin.val_injective
    rw [hshape j, hshape k, hj, hk]
  let L : List (List ℕ) := List.ofFn row
  have hLnd : L.flatten.Nodup := by
    refine List.nodup_flatten.mpr ⟨fun r hr => ?_, List.pairwise_ofFn.mpr fun j k h => hsep h.ne⟩
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (List.nodup_append.mp (List.nodup_cons.mp (hnd j)).2).1
  have hpair : L.Pairwise fun a b => ¬(a = [] ∧ b = []) :=
    List.pairwise_ofFn.mpr fun j k h hjk => h.ne (hone hjk.1 hjk.2)
  obtain ⟨F, hF⟩ : ∃ F, F = L.filter (·.isEmpty) := ⟨_, rfl⟩
  have hperm : (F ++ L.filter fun r => !r.isEmpty).Perm L := hF ▸ List.filter_append_perm _ L
  have hFpw : F.Pairwise fun a b => ¬(a = [] ∧ b = []) := hF ▸ hpair.sublist List.filter_sublist
  have hFnil : ∀ r ∈ F, r = [] := fun r hr => by
    rw [hF] at hr
    exact List.isEmpty_iff.mp (List.of_mem_filter hr)
  have hG : ∀ r ∈ L.filter (fun r => !r.isEmpty), r ≠ [] := fun r hr hnil => by
    have h := List.of_mem_filter hr
    simp [hnil] at h
  refine ⟨F ++ L.filter fun r => !r.isEmpty, ?_, ?_, ?_, ?_⟩
  · change _ = J
    rw [hperm.length_eq, List.length_ofFn]
  · exact hperm.flatten.nodup_iff.mpr hLnd
  · intro r hr
    rcases F with _ | ⟨a, _ | ⟨b, F'⟩⟩
    · exact hG r (List.mem_of_mem_tail hr)
    · exact hG r hr
    · exact absurd ⟨hFnil a (by simp), hFnil b (by simp)⟩
        (List.rel_of_pairwise_cons hFpw (List.mem_cons_self ..))
  · intro r hr
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp (hperm.subset hr)
    exact hrowok j

/-! ### Certificate size -/

-- Each inner vertex is reached from its predecessor along an input edge.
private theorem endpoint_of_isChain {E : List (ℕ × ℕ)} {t : ℕ} :
    ∀ (r : List ℕ) (s : ℕ), ((s :: (r ++ [t])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) →
      ∀ a ∈ r, ∃ e ∈ E, a = e.1 ∨ a = e.2
  | [], _, _ => fun _ h => absurd h List.not_mem_nil
  | b :: r, s, h => fun a ha => by
    obtain ⟨hj, hr⟩ := List.isChain_cons_cons.mp h
    obtain rfl | ha := List.mem_cons.mp ha
    · exact hj.elim (fun he => ⟨_, he, Or.inr rfl⟩) fun he => ⟨_, he, Or.inl rfl⟩
    · exact endpoint_of_isChain r b hr a ha

private theorem size_le {i : Inst} {C : List (List ℕ)} (hc : Fits i C) :
    let m := (bitEncode i).length
    (bitEncode C).length ≤ 2 * (m * (2 * m + 1)) + (m + 1) := by
  intro m
  obtain ⟨-, hnd, htail, hrows⟩ := hc
  let E := i.2.1
  have hend : ∀ a ∈ C.flatten, ∃ e ∈ E, a = e.1 ∨ a = e.2 := by
    intro a ha
    obtain ⟨r, hr, ha⟩ := List.mem_flatten.mp ha
    exact endpoint_of_isChain r _ (hrows r hr).2.2.2 a ha
  have hsub : C.flatten ⊆ E.map Prod.fst ++ E.map Prod.snd := by
    intro a ha
    obtain ⟨e, he, rfl | rfl⟩ := hend a ha
    · exact List.mem_append_left _ (List.mem_map_of_mem he)
    · exact List.mem_append_right _ (List.mem_map_of_mem he)
  have hE : 2 * (bitEncode E).length ≤ m := by
    have h := PolyRaw.length_encode_snd_le i
    rw [PolyRaw.length_encode_prod i.2] at h
    unfold E
    omega
  have hflat : C.flatten.length ≤ m := by
    have hlen := hnd.length_le_of_subset hsub
    simp only [List.length_append, List.length_map] at hlen
    have := PolyRaw.length_le_encode_list E
    omega
  have hC : C.length ≤ m + 1 := by
    -- Only the first row may be empty, so the rows are at most one more than their entries.
    have h1 := List.length_le_sum_of_one_le (C.tail.map List.length) fun m hm => by
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hm
      exact List.length_pos_iff.mpr (htail r hr)
    have h2 := ((List.tail_sublist C).map List.length).sum_le_sum fun _ _ => Nat.zero_le _
    have h3 : C.flatten.length = (C.map List.length).sum := List.length_flatten
    rw [List.length_map, List.length_tail] at h1
    omega
  have hbits : (bitEncode C.flatten).length ≤ m * (2 * m + 1) := by
    refine (PolyRaw.length_encode_list_le C.flatten m ?_).trans (Nat.mul_le_mul_right _ hflat)
    intro a ha
    obtain ⟨e, he, ha⟩ := hend a ha
    have hlen := PolyRaw.length_encode_mem_le he
    rw [PolyRaw.length_encode_prod e] at hlen
    rcases ha with rfl | rfl <;> omega
  -- Framing each row doubles its payload and adds one marker bit.
  have hframe (L : List (List ℕ)) :
      (bitEncode L).length = 2 * (bitEncode L.flatten).length + L.length := by
    induction L with
    | nil => rfl
    | cons r L ih =>
      rw [PolyRaw.encode_cons, List.length_append, length_delimit, ih, List.flatten_cons,
        PolyRaw.encode_append, List.length_append, List.length_cons]
      omega
  rw [hframe]
  omega

/-! ### The verifier on decoded inputs -/

/-- Accept a decoded instance and rows exactly when the instance is well formed and the rows
satisfy the certificate conditions. -/
private def check (z : Inst × List (List ℕ)) : Bool :=
  @decide (WellFormed z.1 ∧ Fits z.1 z.2) (by unfold WellFormed Fits; infer_instance)

attribute [local fun_prop] PolyRaw.le PolyRaw.tail PolyRaw.zip

private theorem polyCheck : PolyRaw check := by
  have chain (E : List (ℕ × ℕ)) (s t : ℕ) (r : List ℕ) :
      ((s :: (r ++ [t])).IsChain fun a b => (a, b) ∈ E ∨ (b, a) ∈ E) ↔
        ∀ e ∈ (s :: r).zip (r ++ [t]), e ∈ E ∨ (e.2, e.1) ∈ E := by
    rw [← List.cons_append, List.isChain_cons_append_singleton_iff_forall₂, List.forall₂_iff_zip]
    simp only [List.length_cons, List.length_append, List.length_nil, true_and, Prod.forall]
  unfold check WellFormed Fits RowOk
  simp only [Bool.decide_and, List.decide_forall_mem, ne_eq, decide_not, chain,
    ← List.dedup_eq_self, Bool.decide_or]
  fun_prop

/-! ### Membership in NP -/

/-- **MAXIMUM LENGTH-BOUNDED DISJOINT PATHS belongs to NP.** A yes-instance has a polynomially
bounded certificate checkable in polynomial time. -/
public theorem maximumLengthBoundedDisjointPaths_mem_NP :
    maximumLengthBoundedDisjointPathsDec ∈ Cslib.Complexity.NP := by
  have c := polyCanonical_nat
  have d := polyDecodable_nat
  have ci : PolyCanonical Inst := polyCanonical_prod c (polyCanonical_prod
    (polyCanonical_list (polyCanonical_prod c c))
    (polyCanonical_prod c (polyCanonical_prod c (polyCanonical_prod c c))))
  have di : PolyDecodable Inst := polyDecodable_prod d (polyDecodable_prod
    (polyDecodable_list (polyDecodable_prod d d))
    (polyDecodable_prod d (polyDecodable_prod d (polyDecodable_prod d d))))
  refine mem_NP_of_polyRaw ci di (polyCanonical_list (polyCanonical_list c))
    (polyDecodable_list (polyDecodable_list d))
    (P := fun i => WellFormed i ∧ MaximumLengthBoundedDisjointPathsFeasible i) ?_ polyCheck ?_
    (2 * (Polynomial.X * (2 * Polynomial.X + 1)) + (Polynomial.X + 1)) ?_
  · intro x
    cases h : bitDecode (α := Inst) x <;> simp [maximumLengthBoundedDisjointPathsDec, h]
  · intro i C h
    simp only [check, decide_eq_true_eq] at h
    exact ⟨h.1, feasible_of_fits h.1 h.2⟩
  · rintro i ⟨hw, hf⟩
    obtain ⟨C, hC⟩ := fits_of_feasible hw hf
    exact ⟨C, by simp [check, hw, hC], by simpa using size_le hC⟩

end MetaMathlibExt.Complexity.NPComplete.MaximumLengthBoundedDisjointPaths
