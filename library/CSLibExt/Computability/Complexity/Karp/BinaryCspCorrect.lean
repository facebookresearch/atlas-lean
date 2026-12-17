/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.Karp.BinaryCsp

/-!
# 3-COLOR to BINARY CONSTRAINT SATISFACTION: correctness and size

Correctness of the reduction `reduceCsp` of `Karp.BinaryCsp`: well-formedness of the CSP of a
graph is the vertex-range condition of `col3Dec` (`wellFormed_cspOfGraph_iff`); under that
condition feasibility is 3-colorability (`binaryCspFeasible_cspOfGraph_iff`); hence
`col3Dec x = binaryCspDec (reduceCsp x)` for every bit string `x`
(`col3Dec_eq_binaryCspDec_reduceCsp`), the correctness component of
`Cslib.Complexity.PolyManyOneRed col3Dec binaryCspDec`. The image has length at most
`57 |x| + 3` (`length_reduceCsp_le`).
-/

@[expose] public section

namespace Cslib.Complexity.Karp

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.Complexity.NPComplete.BinaryCsp

/-- **Well-formedness is the vertex-range condition.** The binary CSP of $n$ and $es$ is well
formed exactly when every pair $(u, v)$ of $es$ has $u < n$ and $v < n$. -/
theorem wellFormed_cspOfGraph_iff (n : ℕ) (es : List (ℕ × ℕ)) :
    WellFormed (cspOfGraph n es) ↔ ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
 by
  simp only [WellFormed, cspOfGraph, List.length_replicate,
    List.forall_mem_map]

private theorem csp_s1_mem_cspNe_iff (x y : Fin 3) :
    ((x : ℕ), (y : ℕ)) ∈ cspNe ↔ x ≠ y := by
  revert x y
  decide

private theorem csp_s1_mem_cspEq_self (x : Fin 3) :
    ((x : ℕ), (x : ℕ)) ∈ cspEq := by
  revert x
  decide

private theorem csp_s1_mem_cspColors (x : Fin 3) :
    (x : ℕ) ∈ cspColors := by
  revert x
  decide

private theorem csp_s1_mem_cspColors_lt {a : ℕ}
    (h : a ∈ cspColors) : a < 3 := by
  simp only [cspColors, List.mem_cons, List.not_mem_nil,
    or_false] at h
  omega

private theorem csp_s1_fst_getD {n : ℕ} {es : List (ℕ × ℕ)}
    {d : ℕ} (hd : d < n) :
    (cspOfGraph n es).1.getD d [] = cspColors := by
  change (List.replicate n cspColors).getD d [] = cspColors
  exact List.getD_replicate _ hd

private theorem csp_s1_getD_ofFn {n : ℕ} (f : Fin n → ℕ)
    (d : ℕ) (hd : d < n) :
    (List.ofFn f).getD d 0 = f ⟨d, hd⟩ := by
  simp [List.getD_eq_getElem?_getD, hd]

private theorem csp_s1_cspEdgeRel_of_ne {u v : ℕ}
    (h : u ≠ v) : cspEdgeRel u v = cspNe := by
  simp [cspEdgeRel, h]

private theorem csp_s1_cspEdgeRel_self (u : ℕ) :
    cspEdgeRel u u = cspEq := by
  simp [cspEdgeRel]

/-- **Feasibility is 3-colorability.** If every pair $(u, v)$ of $es$ has $u < n$ and $v < n$,
the binary CSP of $n$ and $es$ is feasible exactly when the graph of $es$ on $n$ vertices is
3-colorable. -/
theorem binaryCspFeasible_cspOfGraph_iff {n : ℕ} {es : List (ℕ × ℕ)}
    (hes : ∀ e ∈ es, e.1 < n ∧ e.2 < n) :
    BinaryCspFeasible (cspOfGraph n es) ↔ (edgeGraph n es).Colorable 3 :=
 by
  constructor
  · rintro ⟨assign, -, hdom, hsat⟩
    have hdom' : ∀ d (_ : d < n), assign.getD d 0 ∈ cspColors := by
      intro d hd
      have h := hdom d (by simpa [cspOfGraph] using hd)
      rwa [csp_s1_fst_getD hd] at h
    have hlt : ∀ i : Fin n, assign.getD (i : ℕ) 0 < 3 :=
      fun i => csp_s1_mem_cspColors_lt (hdom' (i : ℕ) i.isLt)
    have hsat' : ∀ e ∈ es,
        (assign.getD e.1 0, assign.getD e.2 0) ∈ cspEdgeRel e.1 e.2 := by
      intro e he
      exact hsat _ (List.mem_map.2 ⟨e, he, rfl⟩)
    refine ⟨SimpleGraph.Coloring.mk
      (fun i : Fin n => (⟨assign.getD (i : ℕ) 0, hlt i⟩ : Fin 3)) ?_⟩
    intro u v huv
    simp only [edgeGraph, SimpleGraph.fromRel_adj] at huv
    obtain ⟨hne, hmem | hmem⟩ := huv
    · have h := hsat' ((u : ℕ), (v : ℕ)) hmem
      have huv_ne : ((u : ℕ), (v : ℕ)).1 ≠ ((u : ℕ), (v : ℕ)).2 := by
        change (u : ℕ) ≠ (v : ℕ)
        exact fun h => hne (Fin.ext_iff.2 h)
      rw [csp_s1_cspEdgeRel_of_ne huv_ne] at h
      exact (csp_s1_mem_cspNe_iff ⟨assign.getD (u : ℕ) 0, hlt u⟩
        ⟨assign.getD (v : ℕ) 0, hlt v⟩).1 h
    · have h := hsat' ((v : ℕ), (u : ℕ)) hmem
      have hvu_ne : ((v : ℕ), (u : ℕ)).1 ≠ ((v : ℕ), (u : ℕ)).2 := by
        change (v : ℕ) ≠ (u : ℕ)
        exact fun h => hne (Fin.ext_iff.2 h).symm
      rw [csp_s1_cspEdgeRel_of_ne hvu_ne] at h
      exact ((csp_s1_mem_cspNe_iff ⟨assign.getD (v : ℕ) 0, hlt v⟩
        ⟨assign.getD (u : ℕ) 0, hlt u⟩).1 h).symm
  · rintro ⟨C⟩
    refine ⟨List.ofFn (fun i : Fin n => (C i : ℕ)), ?_, ?_, ?_⟩
    · simp [cspOfGraph]
    · intro d hd
      have hd' : d < n := by simpa [cspOfGraph] using hd
      rw [csp_s1_getD_ofFn _ d hd', csp_s1_fst_getD hd']
      exact csp_s1_mem_cspColors _
    · have hcon : ∀ e ∈ es,
          ((List.ofFn fun i : Fin n => (C i : ℕ)).getD e.1 0,
          (List.ofFn fun i : Fin n => (C i : ℕ)).getD e.2 0) ∈
          cspEdgeRel e.1 e.2 := by
        intro e he
        obtain ⟨hu, hv⟩ := hes e he
        by_cases huv : e.1 = e.2
        · rw [huv, csp_s1_cspEdgeRel_self, csp_s1_getD_ofFn _ _ hv]
          exact csp_s1_mem_cspEq_self _
        · rw [csp_s1_cspEdgeRel_of_ne huv, csp_s1_getD_ofFn _ _ hu,
            csp_s1_getD_ofFn _ _ hv]
          apply (csp_s1_mem_cspNe_iff _ _).2
          apply C.valid
          simp only [edgeGraph, SimpleGraph.fromRel_adj]
          refine ⟨?_, Or.inl he⟩
          exact fun h => huv (congrArg Fin.val h)
      intro c hc
      simp only [cspOfGraph, List.mem_map] at hc
      obtain ⟨e, he, rfl⟩ := hc
      exact hcon e he

/-- **The infeasible instance is infeasible.** -/
theorem not_binaryCspFeasible_noCsp : ¬ BinaryCspFeasible noCsp :=
 by
  rintro ⟨assign, -, hdom, -⟩
  have h0 := hdom 0 (by decide)
  have hr : noCsp.1.getD 0 [] = ([] : List ℕ) := rfl
  rw [hr] at h0
  simp at h0

/-- **Deciding an encoded instance.** BINARY CONSTRAINT SATISFACTION accepts the canonical
encoding of an instance exactly when the instance is well formed and feasible. -/
theorem binaryCspDec_bitEncode_eq_true_iff (i : BinaryCspInstance) :
    binaryCspDec (bitEncode i) = true ↔ WellFormed i ∧ BinaryCspFeasible i :=
 by
  simp only [binaryCspDec, bitDecode_bitEncode, decide_eq_true_eq]

/-- **Correctness of the reduction.** For every bit string $x$, 3-COLOR accepts $x$ exactly when
BINARY CONSTRAINT SATISFACTION accepts the image of $x$ under the reduction map. This is the
correctness component of `Cslib.Complexity.PolyManyOneRed col3Dec binaryCspDec`. -/
theorem col3Dec_eq_binaryCspDec_reduceCsp (x : List Bool) :
    col3Dec x = binaryCspDec (reduceCsp x) :=
 by
  cases hdec : decodeE x with
  | none =>
      have hR : reduceCsp x = bitEncode noCsp := by simp [reduceCsp, hdec]
      have hF : ¬ (WellFormed noCsp ∧ BinaryCspFeasible noCsp) :=
        fun h => not_binaryCspFeasible_noCsp h.2
      have hB : binaryCspDec (reduceCsp x) = false := by
        rw [hR]
        cases hbt : binaryCspDec (bitEncode noCsp)
        · rfl
        · exact absurd ((binaryCspDec_bitEncode_eq_true_iff noCsp).1 hbt) hF
      have hnone : ¬ ∃ n es, encodeE n es = x ∧
          (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3 := by
        rintro ⟨n, es, hx, -, -⟩
        have h1 := decodeE_encodeE n es
        rw [hx, hdec] at h1
        cases h1
      have hC : col3Dec x = false := by
        simp only [col3Dec, decide_eq_false_iff_not]
        exact hnone
      rw [hC, hB]
  | some p =>
      obtain ⟨n, es⟩ := p
      have henc : encodeE n es = x := encodeE_of_decodeE hdec
      have hR : reduceCsp x = bitEncode (cspOfGraph n es) := by
        simp [reduceCsp, hdec]
      have key : (∃ n es, encodeE n es = x ∧
          (∀ e ∈ es, e.1 < n ∧ e.2 < n) ∧ (edgeGraph n es).Colorable 3) ↔
          WellFormed (cspOfGraph n es) ∧ BinaryCspFeasible (cspOfGraph n es) := by
        constructor
        · rintro ⟨n', es', hx', hb', hc'⟩
          have h2 := decodeE_encodeE n' es'
          rw [hx', hdec] at h2
          simp only [Option.some.injEq, Prod.mk.injEq] at h2
          obtain ⟨hn, hes⟩ := h2
          rw [hn, hes]
          exact ⟨(wellFormed_cspOfGraph_iff n' es').2 hb',
            (binaryCspFeasible_cspOfGraph_iff hb').2 hc'⟩
        · rintro ⟨hw, hf⟩
          have hb : ∀ e ∈ es, e.1 < n ∧ e.2 < n :=
            (wellFormed_cspOfGraph_iff n es).1 hw
          exact ⟨n, es, henc, hb,
            (binaryCspFeasible_cspOfGraph_iff hb).1 hf⟩
      have hiff := binaryCspDec_bitEncode_eq_true_iff (cspOfGraph n es)
      rw [hR, Bool.eq_iff_iff]
      constructor
      · intro hcol
        simp only [col3Dec, decide_eq_true_eq] at hcol
        exact hiff.2 (key.1 hcol)
      · intro hbin
        simp only [col3Dec, decide_eq_true_eq]
        exact key.2 (hiff.1 hbin)

/-- **Correctness, forward direction.** -/
theorem binaryCspDec_reduceCsp_of_col3Dec {x : List Bool} (h : col3Dec x = true) :
    binaryCspDec (reduceCsp x) = true :=
  (col3Dec_eq_binaryCspDec_reduceCsp x) ▸ h

/-- **Correctness, backward direction.** -/
theorem col3Dec_of_binaryCspDec_reduceCsp {x : List Bool}
    (h : binaryCspDec (reduceCsp x) = true) : col3Dec x = true :=
  (col3Dec_eq_binaryCspDec_reduceCsp x).symm ▸ h

private theorem csp_s2_len_colors : (bitEncode cspColors).length = 9 := by
  decide

private theorem csp_s2_len_ne : (bitEncode cspNe).length = 54 := by
  decide

private theorem csp_s2_len_eq : (bitEncode cspEq).length = 27 := by
  decide

private theorem csp_s2_len_noCsp : (bitEncode noCsp).length = 3 := by
  decide

private theorem csp_s2_gen_pair {α β : Type}
    [MetaMathlibExt.BitstringEncoding α]
    [MetaMathlibExt.BitstringEncoding β] (a : α) (b : β) :
    (bitEncode (a, b)).length =
      2 * (bitEncode a).length + 1 + (bitEncode b).length := by
  have h : bitEncode (a, b) =
      delimit (bitEncode a) ++ bitEncode b := rfl
  rw [h, List.length_append, length_delimit]

private theorem csp_s2_gen_cons {α : Type}
    [MetaMathlibExt.BitstringEncoding α] (x : α) (xs : List α) :
    (bitEncode (x :: xs)).length =
      2 * (bitEncode x).length + 1 + (bitEncode xs).length := by
  have h1 : bitEncode (x :: xs) =
      delimit (bitEncode x) ++ bitEncode xs := rfl
  rw [h1, List.length_append, length_delimit]

private theorem csp_s2_gen_nil {α : Type}
    [MetaMathlibExt.BitstringEncoding α] :
    (bitEncode ([] : List α)).length = 0 := rfl

private theorem csp_s2_size_le (k : ℕ) : k.size ≤ k :=
  Nat.size_le.2 Nat.lt_two_pow_self

private theorem csp_s2_enc_nil (n : ℕ) :
    (encodeE n []).length = n + 1 := by
  simp [encodeE]

private theorem csp_s2_enc_cons (n u v : ℕ) (es : List (ℕ × ℕ)) :
    (encodeE n ((u, v) :: es)).length =
      (encodeE n es).length + (u + v + 2) := by
  simp [encodeE]
  omega

private theorem csp_s2_rep_colors (n : ℕ) :
    (bitEncode (List.replicate n cspColors)).length = 19 * n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, csp_s2_gen_cons, csp_s2_len_colors, ih]
    omega

private theorem csp_s2_triple_len (u v : ℕ) (R : List (ℕ × ℕ)) :
    (bitEncode (u, v, R)).length =
      2 * u.size + 1 + (2 * v.size + 1 + (bitEncode R).length) := by
  have h1 : (bitEncode (u, (v, R))).length =
      2 * (bitEncode u).length + 1 + (bitEncode (v, R)).length :=
    csp_s2_gen_pair u (v, R)
  have h2 : (bitEncode (v, R)).length =
      2 * (bitEncode v).length + 1 + (bitEncode R).length :=
    csp_s2_gen_pair v R
  rw [MetaMathlibExt.BinaryNatEncoding.length_bitEncode] at h1 h2
  rw [h2] at h1
  exact h1

private theorem csp_s2_rel_bound (u v : ℕ) :
    (bitEncode (cspEdgeRel u v)).length ≤ 54 := by
  unfold cspEdgeRel
  split
  · rw [csp_s2_len_eq]
    decide
  · rw [csp_s2_len_ne]

private theorem csp_s2_csp_nil (n : ℕ) :
    (bitEncode (cspOfGraph n [])).length = 38 * n + 1 := by
  have hpair := csp_s2_gen_pair (List.replicate n cspColors)
    ([] : List (ℕ × ℕ × List (ℕ × ℕ)))
  have hrep := csp_s2_rep_colors n
  have hnil := csp_s2_gen_nil (α := ℕ × ℕ × List (ℕ × ℕ))
  unfold cspOfGraph
  simp only [List.map_nil] at hpair ⊢
  rw [hrep, hnil] at hpair
  omega

private theorem csp_s2_csp_cons (n u v : ℕ) (es : List (ℕ × ℕ)) :
    (bitEncode (cspOfGraph n ((u, v) :: es))).length =
      (bitEncode (cspOfGraph n es)).length +
        (4 * u.size + 4 * v.size +
          2 * (bitEncode (cspEdgeRel u v)).length + 5) := by
  have hpair1 := csp_s2_gen_pair (List.replicate n cspColors)
    (((u, v) :: es).map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
  have hpair2 := csp_s2_gen_pair (List.replicate n cspColors)
    (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
  have hcons := csp_s2_gen_cons (u, v, cspEdgeRel u v)
    (es.map fun e => (e.1, e.2, cspEdgeRel e.1 e.2))
  have htri := csp_s2_triple_len u v (cspEdgeRel u v)
  unfold cspOfGraph
  simp only [List.map_cons] at hpair1 ⊢
  rw [hcons, htri] at hpair1
  omega

private theorem csp_s2_edge_bound (u v : ℕ) :
    4 * u.size + 4 * v.size +
        2 * (bitEncode (cspEdgeRel u v)).length + 5 ≤
      57 * (u + v + 2) := by
  have hs1 := csp_s2_size_le u
  have hs2 := csp_s2_size_le v
  have hr := csp_s2_rel_bound u v
  omega

private theorem csp_s2_main (n : ℕ) (es : List (ℕ × ℕ)) :
    (bitEncode (cspOfGraph n es)).length ≤
      57 * (encodeE n es).length + 3 := by
  induction es with
  | nil =>
    rw [csp_s2_csp_nil, csp_s2_enc_nil]
    omega
  | cons e tl ih =>
    obtain ⟨u, v⟩ := e
    rw [csp_s2_csp_cons, csp_s2_enc_cons]
    have hb := csp_s2_edge_bound u v
    omega

/-- **Linear size bound.** The image of a bit string $x$ under the reduction map has length at
most $57 |x| + 3$. -/
theorem length_reduceCsp_le (x : List Bool) : (reduceCsp x).length ≤ 57 * x.length + 3 :=
 by
  cases h : decodeE x with
  | none =>
    simp only [reduceCsp, h]
    rw [csp_s2_len_noCsp]
    omega
  | some p =>
    obtain ⟨n, es⟩ := p
    have heq := encodeE_of_decodeE h
    simp only [reduceCsp, h]
    have hm := csp_s2_main n es
    rw [heq] at hm
    exact hm

end Cslib.Complexity.Karp
