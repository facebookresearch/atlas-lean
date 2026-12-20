/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Computability.Complexity.BoolClosure
import CSLibExt.Computability.Complexity.PolynomialEncoding.Bounds
import CSLibExt.Computability.Complexity.PolynomialEncoding.FrameLoop
import CSLibExt.Computability.Complexity.PolynomialEncoding.ListNat
import CSLibExt.Computability.Complexity.PolynomialEncoding.StreamScan

/-!
# PARTIAL ORDER DIMENSION belongs to NP

An instance `(M, K)` is the adjacency matrix `M` of a digraph on the vertices `0, …, n - 1`, with
`n` the number of rows of `M`, and a bound `K`. A certificate `(N, Q)` lists, for each vertex `u`
in turn, an entry `(iᵤ, rᵤ)`: an index `iᵤ` and the list `rᵤ` of the positions
`(σ₀ u, …, σ_{k-1} u)` of `u` in `k` linear orderings. The check `check` asks that

* `N = n`, `0 < K` and `K` is at most the number of entries of `M`;
* the indices increase strictly along `Q` and stay below `N`, so that different entries have
  different indices;
* every position list has between `1` and `K` positions, each below `N`;
* the position lists of two entries with different indices have the same length and differ at
  every place;
* `M` has one row for each entry of `Q`, each row has one bit for each entry of `Q`, and the bit of
  row `u` at column `v` is `true` exactly when `rᵤ` and `rᵥ` have the same length and every
  position of `rᵤ` is below the position of `rᵥ` at the same place.

Then the matrix is square and the `j`-th positions of the vertices form a permutation `σⱼ` of the
vertices, so `(u, v)` is an arc exactly when `σⱼ u < σⱼ v` for each `j`; acyclicity and
transitivity follow from that since `k ≥ 1`, and `K ≤ n²` from the count of entries.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance of
  dimension at most `K`, and a well-formed instance with a realizer of `k ≤ K` orderings passes
  the certificate `certificateOf` of the realizer. That certificate has at most
  `2n + 1 + n (2 (k + 1) (2n + 1) + 1)` bits (`length_certificateOf_le`), so at most
  `8 (|x| + 1)⁴` bits on an encoding `x` of the instance, since `n ≤ |x|` and `k ≤ K ≤ n²`.
* `checkRaw`: the check read on the raw input with the polynomial-time loops over frames of
  `Cslib.Complexity.PolynomialEncoding.FrameLoop`; `checkRaw_eq` relates it to `check`. The bound
  on `K` compares `K` with the number of frames of the matrix rows read one level down
  (`Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits`), one for each entry, plus one.
* `partialOrderDimension_mem_NP`: PARTIAL ORDER DIMENSION belongs to NP.

The verifier `verify` and its running-time proof `polyVerify` are adapted from those of
`ConjunctiveBooleanQueryMemNP.lean`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

open MetaMathlibExt BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding.FrameLoop
open MetaMathlibExt.ComplexityTheory.IsPolyTime (combine)

/-! ### The check on decoded instances -/

/-- The certificate `(N, Q)`: a number `N` and, for each vertex in turn, an index and a list of
positions. -/
private abbrev Certificate := ℕ × List (ℕ × List ℕ)

/-- Two position lists of the same length whose entries increase at every place. -/
private def allLt (r r' : List ℕ) : Bool :=
  decide (r.length = r'.length) && (r.zip r').all fun p => decide (p.1 < p.2)

/-- Two entries with the same index, or with position lists of the same length that differ at
every place. -/
private def pairOk (q q' : ℕ × List ℕ) : Bool :=
  decide (q.1 = q'.1) ||
    (decide (q.2.length = q'.2.length) && (q.2.zip q'.2).all fun p => !decide (p.1 = p.2))

/-- The row `row` of the vertex with entry `q` has one bit for each entry `q'` of `Q`, and that
bit is `allLt` of the position lists of `q` and `q'`. -/
private def rowOk (Q : List (ℕ × List ℕ)) (row : List Bool) (q : ℕ × List ℕ) : Bool :=
  decide (row.length = Q.length) && (row.zip Q).all fun p => p.1 == allLt q.2 p.2.2

/-- The check of a certificate `(N, Q)` against a decoded instance `(M, K)`. -/
private def check (i : PartialOrderDimensionInstance) (c : Certificate) : Bool :=
  decide (i.1.length = c.1) && decide (0 < i.2) &&
    decide (i.2 < (i.1.map List.length).sum + 1) &&
    (decide (c.2.length = (c.2.tail ++ [(c.1, [])]).length) &&
      (c.2.zip (c.2.tail ++ [(c.1, [])])).all fun p => decide (p.1.1 < p.2.1)) &&
    c.2.all (fun q => decide (0 < q.2.length) && !decide (i.2 < q.2.length)) &&
    c.2.all (fun q => q.2.all fun r => decide (r < c.1)) &&
    c.2.all (fun q => c.2.all (pairOk q)) &&
    (decide (i.1.length = c.2.length) && (i.1.zip c.2).all fun p => rowOk c.2 p.1 p.2)

/-- A lockstep check over two lists, read place by place. -/
private theorem all_zip_iff {α β : Type} (f : α × β → Bool) (as : List α) (bs : List β) :
    (as.zip bs).all f = true ↔
      ∀ j (ha : j < as.length) (hb : j < bs.length), f (as[j], bs[j]) = true := by
  rw [List.all_eq_true]
  constructor
  · intro h j ha hb
    have hz : j < (as.zip bs).length := by simp [ha, hb]
    simpa using h _ (List.getElem_mem hz)
  · intro h p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < as.length ∧ j < bs.length := by simpa using hj
    simpa using h j hj'.1 hj'.2

/-- `allLt` reads place by place. -/
private theorem allLt_iff {r r' : List ℕ} (h : r.length = r'.length) :
    allLt r r' = true ↔ ∀ j (hj : j < r.length), r[j] < r'[j]'(h ▸ hj) := by
  simp only [allLt, h, decide_true, Bool.true_and, all_zip_iff, decide_eq_true_eq]
  exact ⟨fun H j hj => H j hj (h ▸ hj), fun H j hj _ => H j hj⟩

/-! ### Soundness -/

/-- **Soundness.** A passing certificate gives a well-formed instance of dimension at most `K`. -/
private theorem check_sound {i : PartialOrderDimensionInstance} {c : Certificate}
    (h : check i c = true) : WellFormed i ∧ PartialOrderDimensionFeasible i := by
  obtain ⟨M, K⟩ := i
  obtain ⟨N, Q⟩ := c
  simp only [check, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hMN, hK0⟩, hKle⟩, hlen, hchain⟩, hR⟩, hrank⟩, hpair⟩, hMQ, hrows⟩ := h
  -- One entry for each vertex, and at least one vertex.
  have hQn : Q.length = M.length := hMQ.symm
  have hQpos : 0 < Q.length := by
    have : (Q.tail ++ [(N, ([] : List ℕ))]).length = Q.length - 1 + 1 := by simp
    omega
  -- Consecutive indices increase, so the indices increase along `Q`.
  have hstep : ∀ j (hj : j + 1 < Q.length), Q[j].1 < Q[j + 1].1 := by
    intro j hj
    have := (all_zip_iff _ _ _).mp hchain j (by omega) (by rw [← hlen]; omega)
    simp only [decide_eq_true_eq] at this
    simpa [List.getElem_append_left (by simp; omega : j < Q.tail.length)] using this
  have hgap : ∀ d j (hj : j + d < Q.length), Q[j].1 + d ≤ Q[j + d].1 := by
    intro d
    induction d with
    | zero => intro j hj; simp
    | succ d ih =>
      intro j hj
      have h₁ := ih j (by omega)
      have h₂ := hstep (j + d) (by omega)
      have e : j + (d + 1) = j + d + 1 := by omega
      simp only [e]
      omega
  have hidx : ∀ (u v : ℕ) (hu : u < Q.length) (hv : v < Q.length), Q[u].1 = Q[v].1 → u = v := by
    intro u v hu hv he
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with huv | huv
    · have := hgap (v - u) u (by omega)
      simp only [show u + (v - u) = v by omega] at this
      omega
    · have := hgap (u - v) v (by omega)
      simp only [show v + (u - v) = u by omega] at this
      omega
  -- Two different vertices have position lists of the same length that differ at every place.
  have hdiff : ∀ (u v : ℕ) (hu : u < Q.length) (hv : v < Q.length), u ≠ v →
      Q[u].2.length = Q[v].2.length ∧
        ∀ j (hj : j < Q[u].2.length) (hj' : j < Q[v].2.length), Q[u].2[j] ≠ Q[v].2[j] := by
    intro u v hu hv hne
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair _ (List.getElem_mem hu)) _
      (List.getElem_mem hv)
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
    rcases hp with hp | ⟨hl, hp⟩
    · exact absurd (hidx u v hu hv hp) hne
    · refine ⟨hl, fun j hj hj' => ?_⟩
      have := (all_zip_iff _ _ _).mp hp j hj hj'
      simpa using this
  -- The number `k` of orderings.
  obtain ⟨k, hk⟩ : ∃ k, (Q[0]'hQpos).2.length = k := ⟨_, rfl⟩
  have hlenk : ∀ (u : ℕ) (hu : u < Q.length), Q[u].2.length = k := by
    intro u hu
    by_cases hu0 : u = 0
    · subst hu0; exact hk
    · exact (hdiff 0 u hQpos hu (Ne.symm hu0)).1.symm.trans hk
  have hk1 : 0 < k ∧ k ≤ K := by
    have := List.all_eq_true.mp hR _ (List.getElem_mem hQpos)
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true',
      decide_eq_false_iff_not, not_lt, hk] at this
    exact this
  -- The rows: row `u` has a bit for each vertex `v`, which compares the position lists.
  have hrow : ∀ (u : ℕ) (hu : u < M.length), M[u].length = M.length ∧
      ∀ (v : ℕ) (hv : v < M[u].length) (hv' : v < Q.length),
        M[u][v] = allLt (Q[u]'(by omega)).2 Q[v].2 := by
    intro u hu
    have := (all_zip_iff _ _ _).mp hrows u hu (by omega)
    simp only [rowOk, Bool.and_eq_true, decide_eq_true_eq] at this
    obtain ⟨hl, hall⟩ := this
    refine ⟨by omega, fun v hv hv' => ?_⟩
    have := (all_zip_iff _ _ _).mp hall v hv hv'
    simpa using this
  have hsq : ∀ row ∈ M, row.length = M.length := by
    intro row hr
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hr
    exact (hrow u hu).1
  -- The arcs of the digraph.
  have harc : ∀ u v : Fin M.length, Arc (M, K) u v ↔
      allLt (Q[(u : ℕ)]'(by omega)).2 (Q[(v : ℕ)]'(by omega)).2 = true := by
    intro u v
    obtain ⟨hl, hb⟩ := hrow u u.isLt
    have hv : (v : ℕ) < M[(u : ℕ)].length := by omega
    simp only [Arc, List.getD_eq_getElem _ _ u.isLt, List.getD_eq_getElem _ _ hv]
    rw [hb v hv (by omega)]
  -- The orderings: the `j`-th positions of the vertices.
  have hpos : ∀ (j : Fin k) (u : Fin M.length),
      (Q[(u : ℕ)]'(by omega)).2[(j : ℕ)]'(by rw [hlenk]; exact j.isLt) < M.length := by
    intro j u
    have := List.all_eq_true.mp (List.all_eq_true.mp hrank _
      (List.getElem_mem (show (u : ℕ) < Q.length by omega))) _
      (List.getElem_mem (show (j : ℕ) < (Q[(u : ℕ)]'(by omega)).2.length by
        rw [hlenk]; exact j.isLt))
    simpa [hMN] using this
  let f : Fin k → Fin M.length → Fin M.length := fun j u => ⟨_, hpos j u⟩
  have hinj : ∀ j, Function.Injective (f j) := by
    intro j u v he
    simp only [f, Fin.mk.injEq] at he
    by_contra hne
    have hne' : (u : ℕ) ≠ v := fun e => hne (Fin.ext e)
    exact (hdiff u v (by omega) (by omega) hne').2 j (by rw [hlenk]; exact j.isLt)
      (by rw [hlenk]; exact j.isLt) he
  let σ : Fin k → Equiv.Perm (Fin M.length) := fun j =>
    Equiv.ofBijective (f j) (Finite.injective_iff_bijective.mp (hinj j))
  have hσ : ∀ u v : Fin M.length, Arc (M, K) u v ↔ ∀ j : Fin k, σ j u < σ j v := by
    intro u v
    rw [harc u v, allLt_iff (by rw [hlenk, hlenk])]
    simp only [σ, Equiv.ofBijective_apply, f, Fin.mk_lt_mk]
    constructor
    · intro H j
      exact H j (by rw [hlenk]; exact j.isLt)
    · intro H j hj
      exact H ⟨j, by rw [hlenk] at hj; exact hj⟩
  -- Every arc goes up in the first ordering, so no vertex reaches itself.
  have hup : ∀ a b : Fin M.length, Relation.TransGen (Arc (M, K)) a b →
      σ ⟨0, hk1.1⟩ a < σ ⟨0, hk1.1⟩ b := by
    intro a b hab
    induction hab with
    | single h' => exact (hσ _ _).mp h' _
    | tail _ h' ih => exact ih.trans ((hσ _ _).mp h' _)
  have hsum : (M.map List.length).sum = M.length * M.length := by
    rw [List.map_congr_left hsq, List.map_const', List.sum_replicate, smul_eq_mul]
  refine ⟨⟨hsq, fun v hv => lt_irrefl _ (hup v v hv), fun u v w huv hvw => ?_, hK0, ?_⟩,
    k, hk1.2, σ, hσ⟩
  · exact (hσ u w).mpr fun j => ((hσ u v).mp huv j).trans ((hσ v w).mp hvw j)
  · change K ≤ M.length ^ 2
    rw [sq]
    omega

/-! ### Completeness -/

/-- The certificate of a realizer `σ` of `k` orderings of `n` vertices: the number `n` and, for
each vertex `u`, the index `u` and the positions `σ₀ u, …, σ_{k-1} u`. -/
private def certificateOf (n k : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) : Certificate :=
  (n, List.ofFn fun u : Fin n => ((u : ℕ), List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ)))

/-- **Completeness.** A well-formed instance with a realizer of `k ≤ K` orderings passes the
certificate of the realizer. -/
private theorem check_complete {M : List (List Bool)} {K : ℕ} (hw : WellFormed (M, K)) {k : ℕ}
    (hk : k ≤ K) {σ : Fin k → Equiv.Perm (Fin M.length)}
    (hσ : ∀ u v, Arc (M, K) u v ↔ ∀ j : Fin k, σ j u < σ j v) :
    check (M, K) (certificateOf M.length k σ) = true := by
  obtain ⟨hsq, hacyc, -, hK0, hKn⟩ := hw
  have hsq' : ∀ row ∈ M, row.length = M.length := hsq
  have hKn' : K ≤ M.length ^ 2 := hKn
  have hnpos : 0 < M.length := by
    rcases Nat.eq_zero_or_pos M.length with h0 | h0
    · rw [h0] at hKn'
      simp at hKn'
      omega
    · exact h0
  -- At least one ordering: with none, every vertex would be an arc to itself.
  have hk1 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      exact absurd (Relation.TransGen.single ((hσ ⟨0, hnpos⟩ ⟨0, hnpos⟩).mpr fun j => j.elim0))
        (hacyc ⟨0, hnpos⟩)
    · exact h0
  have hsum : (M.map List.length).sum = M.length * M.length := by
    rw [List.map_congr_left hsq', List.map_const', List.sum_replicate, smul_eq_mul]
  set Q : List (ℕ × List ℕ) := List.ofFn fun u : Fin M.length =>
    ((u : ℕ), List.ofFn fun j : Fin k => ((σ j u : Fin M.length) : ℕ)) with hQ
  have hQlen : Q.length = M.length := by simp [Q]
  have hQget : ∀ (u : ℕ) (hu : u < Q.length),
      Q[u] = (u, List.ofFn fun j : Fin k => ((σ j ⟨u, hQlen ▸ hu⟩ : Fin M.length) : ℕ)) := by
    intro u hu
    simp [Q]
  have hmemQ : ∀ q ∈ Q, ∃ u : Fin M.length, q = ((u : ℕ), List.ofFn fun j : Fin k =>
      ((σ j u : Fin M.length) : ℕ)) := by
    intro q hq
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hq
    exact ⟨u, rfl⟩
  -- The arcs compare the position lists.
  have harc : ∀ u v : Fin M.length, Arc (M, K) u v ↔ allLt (List.ofFn fun j : Fin k =>
      ((σ j u : Fin M.length) : ℕ)) (List.ofFn fun j : Fin k =>
        ((σ j v : Fin M.length) : ℕ)) = true := by
    intro u v
    rw [hσ u v, allLt_iff (by simp)]
    simp only [List.length_ofFn, List.getElem_ofFn]
    exact ⟨fun H j hj => H ⟨j, hj⟩, fun H j => H j j.isLt⟩
  have hc : certificateOf M.length k σ = (M.length, Q) := rfl
  rw [hc]
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨trivial, hK0⟩, ?_⟩, ?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_, ?_⟩
  · rw [hsum]
    rw [sq] at hKn'
    omega
  · simp only [List.length_append, List.length_tail, List.length_singleton, hQlen]
    omega
  · intro p hp
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hp
    have hj' : j < Q.length := by rw [List.length_zip] at hj; omega
    simp only [List.getElem_zip]
    rw [hQget j hj']
    by_cases hlast : j + 1 < Q.length
    · rw [List.getElem_append_left (by simp; omega), List.getElem_tail, hQget (j + 1) hlast]
      simp
    · rw [List.getElem_append_right (by simp; omega)]
      simp only [List.getElem_singleton]
      omega
  · intro q hq
    obtain ⟨u, rfl⟩ := hmemQ q hq
    simp only [List.length_ofFn, Bool.not_eq_true', decide_eq_false_iff_not, not_lt]
    exact ⟨hk1, hk⟩
  · intro q hq r hr
    obtain ⟨u, rfl⟩ := hmemQ q hq
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hr
    exact (σ j u).isLt
  · intro q hq q' hq'
    obtain ⟨u, rfl⟩ := hmemQ q hq
    obtain ⟨v, rfl⟩ := hmemQ q' hq'
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.length_ofFn,
      true_and, all_zip_iff, List.getElem_ofFn, Bool.not_eq_true', decide_eq_false_iff_not]
    by_cases huv : (u : ℕ) = v
    · exact Or.inl huv
    · refine Or.inr fun j hj _ he => huv ?_
      have := (σ ⟨j, hj⟩).injective (Fin.ext he)
      exact congrArg Fin.val this
  · exact hQlen.symm
  · intro p hp
    obtain ⟨u, hu, rfl⟩ := List.mem_iff_getElem.mp hp
    have hu' : u < M.length ∧ u < Q.length := by rw [List.length_zip] at hu; omega
    simp only [List.getElem_zip, rowOk, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by rw [hsq' _ (List.getElem_mem hu'.1), hQlen], ?_⟩
    rw [all_zip_iff]
    intro v hv hv'
    rw [hQget u hu'.2, hQget v hv']
    simp only [beq_iff_eq]
    have hvn : v < M.length := by
      have := hsq' _ (List.getElem_mem hu'.1)
      omega
    have e := harc ⟨u, hu'.1⟩ ⟨v, hvn⟩
    simp only [Arc, List.getD_eq_getElem _ _ hu'.1, List.getD_eq_getElem _ _ hv] at e
    exact Bool.eq_iff_iff.mpr e

/-! ### The check on raw bit strings -/

/-- Whether the bit `b` of a matrix cell is `allLt` of the position lists of the entries `q` and
`q'`, read on `delimit q ++ delimit b ++ q'`. -/
private def cellRaw (q b q' : List Bool) : Bool :=
  b.headD false ==
    all2 (fun _ a a' => decide (decodeNat a < decodeNat a')) [] (afterFrame q) (afterFrame q')

/-- A row `row` of the entry `q`, read on `delimit Q ++ delimit row ++ q`. -/
private def rowRaw (Q row q : List Bool) : Bool :=
  all2 cellRaw q row Q

/-- Two entries `q` and `q'`, read on `delimit q ++ q'`. -/
private def pairRaw (q q' : List Bool) : Bool :=
  decide (decodeNat (firstFrame q) = decodeNat (firstFrame q')) ||
    all2 (fun _ a a' => !decide (decodeNat a = decodeNat a')) [] (afterFrame q) (afterFrame q')

/-- The check on a raw instance `x` and a raw certificate `w`. -/
private def checkRaw (x w : List Bool) : Bool :=
  frameCountEq (firstFrame w) (firstFrame x) &&
    decide (decodeNat [] < decodeNat (afterFrame x)) &&
    frameLt (afterFrame x)
      (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (firstFrame x) ++ delimit []) &&
    all2 (fun _ q q' => decide (decodeNat (firstFrame q) < decodeNat (firstFrame q'))) []
      (afterFrame w) (afterFrame (afterFrame w) ++ delimit (delimit (firstFrame w))) &&
    allF (fun K q => frameLt [] (afterFrame q) && !frameLt K (afterFrame q)) (afterFrame x)
      (afterFrame w) &&
    allF (fun N q => allF (fun N r => decide (decodeNat r < decodeNat N)) N (afterFrame q))
      (firstFrame w) (afterFrame w) &&
    allF (fun Q q => allF pairRaw q Q) (afterFrame w) (afterFrame w) &&
    all2 rowRaw (afterFrame w) (firstFrame x) (afterFrame w)

/-! ### The raw check reads the decoded check -/

/-- Dropping the first frame of a decoded list and appending a frame that decodes as `a` gives the
tail of the list followed by `a`. -/
private theorem decode_shift {α : Type} [BitstringEncoding α] {xs z : List Bool} {L : List α}
    {a : α} (hxs : bitDecode (α := List α) xs = some L) (hz : bitDecode (α := α) z = some a) :
    bitDecode (α := List α) (afterFrame xs ++ delimit z) = some (L.tail ++ [a]) := by
  change (undelimitBlocks xs).bind (List.mapM bitDecode) = some L at hxs
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp hxs
  have hx := Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  have key : ∀ cs : List (List Bool),
      List.Forall₂ (fun b a => bitDecode (α := α) b = some a) cs L.tail →
      bitDecode (α := List α) ((cs.map delimit).flatten ++ delimit z) = some (L.tail ++ [a]) := by
    intro cs hcs
    change (undelimitBlocks ((cs.map delimit).flatten ++ delimit z)).bind
      (List.mapM bitDecode) = _
    have e : (cs.map delimit).flatten ++ delimit z = ((cs ++ [z]).map delimit).flatten := by
      simp
    rw [e, undelimitBlocks_flatten_delimit]
    exact List.mapM_eq_some_iff_forall₂.mpr
      (List.rel_append hcs (List.Forall₂.cons hz List.Forall₂.nil))
  cases hf with
  | nil =>
    rw [hx]
    exact key [] List.Forall₂.nil
  | cons _ hrest =>
    rw [hx]
    simp only [List.map_cons, List.flatten_cons, afterFrame_delimit, List.tail_cons]
    exact key _ hrest

/-- The frames of the bits of a decoded bit matrix, read one level down, followed by one empty
frame: one frame for each entry of the matrix, and one more. -/
private theorem frameLt_entries {m : List Bool} {M : List (List Bool)}
    (h : bitDecode (α := List (List Bool)) m = some M) (K : List Bool) :
    frameLt K (Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits m ++ delimit []) =
      decide (decodeNat K < (M.map List.length).sum + 1) := by
  change (undelimitBlocks m).bind (List.mapM bitDecode) = some M at h
  obtain ⟨bs, hb, hm⟩ := Option.bind_eq_some_iff.mp h
  rw [Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hb]
  have hf := List.mapM_eq_some_iff_forall₂.mp hm
  clear h hb hm
  have key : ∀ (bs : List (List Bool)) (M : List (List Bool)),
      List.Forall₂ (fun b row => bitDecode (α := List Bool) b = some row) bs M →
      ∃ cs : List (List Bool),
        Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits (bs.map delimit).flatten =
          (cs.map delimit).flatten ∧ cs.length = (M.map List.length).sum := by
    intro bs M hf
    induction hf with
    | nil => exact ⟨[], by simp [Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits], rfl⟩
    | @cons b row bs M hrow _ ih =>
      obtain ⟨cs, hcs, hlen⟩ := ih
      change (undelimitBlocks b).bind (List.mapM bitDecode) = some row at hrow
      obtain ⟨ds, hd, hdm⟩ := Option.bind_eq_some_iff.mp hrow
      refine ⟨ds ++ cs, ?_, ?_⟩
      · simp only [List.map_cons, List.flatten_cons]
        unfold Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits at hcs ⊢
        rw [Cslib.Complexity.PolynomialEncoding.StreamScan.blocks_frame, hcs,
          Cslib.Complexity.PolynomialEncoding.blocks_decode_sound hd]
        simp
      · have := Cslib.Complexity.PolynomialEncoding.length_eq_of_mapM_eq_some _ hdm
        simp [hlen, this]
  obtain ⟨cs, hcs, hlen⟩ := key bs M hf
  have e : (cs.map delimit).flatten ++ delimit [] = ((cs ++ [[]]).map delimit).flatten := by
    simp
  rw [hcs, e]
  simp only [frameLt, undelimitBlocks_flatten_delimit, List.length_append, List.length_singleton,
    hlen]

private theorem pairRaw_eq {q q' : List Bool} {e e' : ℕ × List ℕ} (hq : bitDecode q = some e)
    (hq' : bitDecode q' = some e') : pairRaw q q' = pairOk e e' := by
  obtain ⟨i, r⟩ := e
  obtain ⟨i', r'⟩ := e'
  obtain ⟨hi, hr⟩ := decode_pair_fields hq
  obtain ⟨hi', hr'⟩ := decode_pair_fields hq'
  have ei : decodeNat (firstFrame q) = i := Option.some.inj hi
  have ei' : decodeNat (firstFrame q') = i' := Option.some.inj hi'
  simp only [pairRaw, pairOk, ei, ei']
  rw [all2_decode (Q := fun a a' : ℕ => !decide (a = a')) hr hr' fun a a' v v' ha ha' => by
    rw [show decodeNat a = v from Option.some.inj ha, show decodeNat a' = v' from
      Option.some.inj ha']]

private theorem rowRaw_eq {Qw row q : List Bool} {Q : List (ℕ × List ℕ)} {R : List Bool}
    {e : ℕ × List ℕ} (hQ : bitDecode Qw = some Q) (hrow : bitDecode row = some R)
    (hq : bitDecode q = some e) : rowRaw Qw row q = rowOk Q R e := by
  obtain ⟨i, r⟩ := e
  obtain ⟨-, hr⟩ := decode_pair_fields hq
  simp only [rowRaw, rowOk]
  refine all2_decode (Q := fun v e' => v == allLt r e'.2) hrow hQ fun b q' v e' hb hq' => ?_
  obtain ⟨i', r'⟩ := e'
  obtain ⟨-, hr'⟩ := decode_pair_fields hq'
  simp only [cellRaw, bool_eq_of_decode hb, List.headD_cons, allLt]
  rw [all2_decode (Q := fun a a' : ℕ => decide (a < a')) hr hr' fun a a' x x' ha ha' => by
    rw [show decodeNat a = x from Option.some.inj ha, show decodeNat a' = x' from
      Option.some.inj ha']]

/-- On a decoded instance and certificate, the raw check is the check. -/
private theorem checkRaw_eq {x w : List Bool} {i : PartialOrderDimensionInstance}
    {c : Certificate} (hx : bitDecode x = some i) (hw : bitDecode w = some c) :
    checkRaw x w = check i c := by
  obtain ⟨M, K⟩ := i
  obtain ⟨N, Q⟩ := c
  obtain ⟨hM, hK⟩ := decode_pair_fields hx
  obtain ⟨hN, hQ⟩ := decode_pair_fields hw
  have eK : decodeNat (afterFrame x) = K := Option.some.inj hK
  have eN : decodeNat (firstFrame w) = N := Option.some.inj hN
  have e0 : decodeNat [] = 0 := rfl
  have hz : bitDecode (α := ℕ × List ℕ) (delimit (firstFrame w)) = some (N, []) := by
    have hu := undelimit_delimit (firstFrame w) []
    have f₁ := firstFrame_delimit (firstFrame w) []
    have f₂ := afterFrame_delimit (firstFrame w) []
    rw [List.append_nil] at hu f₁ f₂
    have hs : (bitDecode (α := ℕ × List ℕ) (delimit (firstFrame w))).isSome := by
      rw [decode_pair_isSome, hu, f₁, f₂]
      rfl
    obtain ⟨⟨a, r⟩, hv⟩ := Option.isSome_iff_exists.mp hs
    obtain ⟨ha, hr⟩ := decode_pair_fields hv
    rw [f₁] at ha
    rw [f₂] at hr
    have ha' : decodeNat (firstFrame w) = a := Option.some.inj ha
    have hr' : ([] : List ℕ) = r := Option.some.inj hr
    rw [hv, ← ha', eN, ← hr']
  have h₁ : frameCountEq (firstFrame w) (firstFrame x) = decide (M.length = N) := by
    rw [frameCountEq_decode hM, eN]
  have h₂ : all2 (fun _ q q' => decide (decodeNat (firstFrame q) < decodeNat (firstFrame q')))
      [] (afterFrame w) (afterFrame (afterFrame w) ++ delimit (delimit (firstFrame w))) =
      (decide (Q.length = (Q.tail ++ [(N, [])]).length) &&
        (Q.zip (Q.tail ++ [(N, [])])).all fun p => decide (p.1.1 < p.2.1)) := by
    refine all2_decode (Q := fun e e' : ℕ × List ℕ => decide (e.1 < e'.1)) hQ (decode_shift hQ hz)
      fun q q' e e' hq hq' => ?_
    obtain ⟨i, r⟩ := e
    obtain ⟨i', r'⟩ := e'
    rw [show decodeNat (firstFrame q) = i from Option.some.inj (decode_pair_fields hq).1,
      show decodeNat (firstFrame q') = i' from Option.some.inj (decode_pair_fields hq').1]
  have h₃ : allF (fun K q => frameLt [] (afterFrame q) && !frameLt K (afterFrame q))
      (afterFrame x) (afterFrame w) =
      Q.all fun q => decide (0 < q.2.length) && !decide (K < q.2.length) := by
    refine allF_decode hQ fun q e hq => ?_
    obtain ⟨i, r⟩ := e
    obtain ⟨-, hr⟩ := decode_pair_fields hq
    rw [frameLt_decode hr, frameLt_decode hr, e0, eK]
  have h₄ : allF (fun N q => allF (fun N r => decide (decodeNat r < decodeNat N)) N
      (afterFrame q)) (firstFrame w) (afterFrame w) =
      Q.all fun q => q.2.all fun r => decide (r < N) := by
    refine allF_decode hQ fun q e hq => ?_
    obtain ⟨i, r⟩ := e
    obtain ⟨-, hr⟩ := decode_pair_fields hq
    refine allF_decode hr fun a v ha => ?_
    rw [show decodeNat a = v from Option.some.inj ha, eN]
  have h₅ : allF (fun Q q => allF pairRaw q Q) (afterFrame w) (afterFrame w) =
      Q.all fun q => Q.all (pairOk q) :=
    allF_decode hQ fun q e hq => allF_decode hQ fun q' e' hq' => pairRaw_eq hq hq'
  have h₆ : all2 rowRaw (afterFrame w) (firstFrame x) (afterFrame w) =
      (decide (M.length = Q.length) && (M.zip Q).all fun p => rowOk Q p.1 p.2) :=
    all2_decode (Q := fun row e => rowOk Q row e) hM hQ fun row q R e hrow hq =>
      rowRaw_eq hQ hrow hq
  simp only [checkRaw, check, h₁, h₂, h₃, h₄, h₅, h₆, frameLt_entries hM, e0, eK]

/-! ### The verifier is polynomial-time -/

private theorem polyCheckRaw {X W : List Bool → List Bool} (hX : IsPolyTime X)
    (hW : IsPolyTime W) : IsPolyTime fun s => checkRaw (X s) (W s) := by
  have hF := polyFirstFrame
  have hA := polyAfterFrame
  have hE : IsPolyTime fun _ : List Bool => ([] : List Bool) :=
    MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst []
  have hLt : IsPolyTime fun s => decide (decodeNat (firstFrame (afterFrame s)) <
      decodeNat (afterFrame (afterFrame s))) :=
    polyNatLt (hA.comp hF) (hA.comp hA)
  have hNe : IsPolyTime fun s => !decide (decodeNat (firstFrame (afterFrame s)) =
      decodeNat (afterFrame (afterFrame s))) :=
    polyNotB (polyNatEq (hA.comp hF) (hA.comp hA))
  have hCell : IsPolyTime fun s => cellRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    combine (fun a b => a == b) (polyHead (hA.comp hF))
      (polyAll2 (P := fun _ a a' => decide (decodeNat a < decodeNat a')) hLt hE (hF.comp hA)
        ((hA.comp hA).comp hA))
  have hRow : IsPolyTime fun s => rowRaw (firstFrame s) (firstFrame (afterFrame s))
      (afterFrame (afterFrame s)) :=
    polyAll2 hCell (hA.comp hA) (hA.comp hF) hF
  have hPair : IsPolyTime fun s => pairRaw (firstFrame s) (afterFrame s) :=
    combine Bool.or (polyNatEq (hF.comp hF) (hA.comp hF))
      (polyAll2 (P := fun _ a a' => !decide (decodeNat a = decodeNat a')) hNe hE (hF.comp hA)
        (hA.comp hA))
  have hDist : IsPolyTime fun s => allF pairRaw (afterFrame s) (firstFrame s) :=
    polyAllF hPair hA hF
  have hRank : IsPolyTime fun s => allF (fun N r => decide (decodeNat r < decodeNat N))
      (firstFrame s) (afterFrame (afterFrame s)) :=
    polyAllF (P := fun N r => decide (decodeNat r < decodeNat N)) (polyNatLt hA hF) hF
      (hA.comp hA)
  have hLen : IsPolyTime fun s => frameLt [] (afterFrame (afterFrame s)) &&
      !frameLt (firstFrame s) (afterFrame (afterFrame s)) :=
    combine Bool.and (polyFrameLt hE (hA.comp hA)) (polyNotB (polyFrameLt hF (hA.comp hA)))
  have hStep : IsPolyTime fun s => decide (decodeNat (firstFrame (firstFrame (afterFrame s))) <
      decodeNat (firstFrame (afterFrame (afterFrame s)))) :=
    polyNatLt ((hA.comp hF).comp hF) ((hA.comp hA).comp hF)
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hMx := hX.comp hF
  have hKx := hX.comp hA
  have hNw := hW.comp hF
  have hQw := hW.comp hA
  have h₁ := polyFrameCountEq hNw hMx
  have h₂ := polyNatLt hE hKx
  have h₃ := polyFrameLt hKx (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
    (hMx.comp hu) (MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyConst (delimit [])))
  have h₄ := polyAll2 (P := fun _ q q' => decide (decodeNat (firstFrame q) <
    decodeNat (firstFrame q'))) hStep hE hQw
    (Cslib.Complexity.PolynomialEncoding.StreamScan.polyAppend
    (hQw.comp hA) ((hNw.comp Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit).comp
      Cslib.Complexity.PolynomialEncoding.StreamScan.polyDelimit))
  have h₅ := polyAllF (P := fun K q => frameLt [] (afterFrame q) && !frameLt K (afterFrame q))
    hLen hKx hQw
  have h₆ := polyAllF (P := fun N q => allF (fun N r => decide (decodeNat r < decodeNat N)) N
    (afterFrame q)) hRank hNw hQw
  have h₇ := polyAllF (P := fun Q q => allF pairRaw q Q) hDist hQw hQw
  have h₈ := polyAll2 hRow hQw hMx hQw
  exact combine Bool.and (combine Bool.and (combine Bool.and (combine Bool.and
    (combine Bool.and (combine Bool.and (combine Bool.and h₁ h₂) h₃) h₄) h₅) h₆) h₇) h₈

/-! ### The certificate is short -/

private theorem length_certificateOf_le (n k : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) :
    (bitEncode (certificateOf n k σ)).length ≤
      2 * n + 1 + n * (2 * ((k + 1) * (2 * n + 1)) + 1) := by
  have hsize : ∀ m ≤ n, m.size ≤ n := fun m hm =>
    (Nat.size_le_size hm).trans (Nat.size_le.mpr Nat.lt_two_pow_self)
  set Q : List (ℕ × List ℕ) := List.ofFn fun u : Fin n =>
    ((u : ℕ), List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ)) with hQ
  have hq : ∀ q ∈ Q, 2 * (bitEncode q).length + 1 ≤ 2 * ((k + 1) * (2 * n + 1)) + 1 := by
    intro q hq
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hq
    have hr := Cslib.Complexity.PolynomialEncoding.list_nat_encode_length_le
      (List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ)) n fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact hsize _ (σ j u).isLt.le
    have hu := hsize u u.isLt.le
    change 2 * (delimit (bitEncode (u : ℕ)) ++
      bitEncode (List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ))).length + 1 ≤ _
    simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode,
      List.length_ofFn] at hr ⊢
    nlinarith
  have hQlen : (bitEncode Q).length ≤ n * (2 * ((k + 1) * (2 * n + 1)) + 1) := by
    change (((Q.map bitEncode).map delimit).flatten).length ≤ _
    rw [List.length_flatten, List.map_map, List.map_map]
    have h := List.sum_le_length_nsmul ((Q.map ((List.length ∘ delimit) ∘ bitEncode)))
      (2 * ((k + 1) * (2 * n + 1)) + 1) fun a ha => by
        obtain ⟨q, hq', rfl⟩ := List.mem_map.mp ha
        simpa using hq q hq'
    simpa [Q] using h
  change (delimit (bitEncode n) ++ bitEncode Q).length ≤ _
  simp only [List.length_append, length_delimit, BinaryNatEncoding.length_bitEncode]
  have := hsize n le_rfl
  omega

/-! ### Copied helpers -/

-- Adapted from the private `verify` of `ConjunctiveBooleanQueryMemNP.lean`.
/-- **The verifier.** The instance and the certificate decode, and the raw check passes. -/
private def verify (q : List Bool × List Bool) : Bool :=
  (bitDecode (α := PartialOrderDimensionInstance) q.1).isSome &&
    (bitDecode (α := Certificate) q.2).isSome && checkRaw q.1 q.2

-- Adapted from the private `polyVerify` of `ConjunctiveBooleanQueryMemNP.lean`.
private theorem polyVerify : IsPolyTime verify := by
  have hu : IsPolyTime Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits :=
    Cslib.Complexity.PolynomialEncoding.StreamScan.polyBlocks _ _ _
  have hX := polyFirstFrame.comp hu
  have hW := polyAfterFrame.comp hu
  have hinst : PolyDecodable PartialOrderDimensionInstance :=
    polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat
  have hcert : PolyDecodable Certificate :=
    polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list polyDecodable_nat)))
  have h := combine Bool.and (combine Bool.and (hinst _ hX) (hcert _ hW)) (polyCheckRaw hX hW)
  refine MetaMathlibExt.Complexity.KeyTheorems.PHCollapse.polyFromRaw h fun q => ?_
  obtain ⟨x, w⟩ := q
  have he : bitEncode (x, w) = delimit (bitEncode x) ++ bitEncode w := rfl
  simp only [he, Function.comp_apply, firstFrame_delimit, afterFrame_delimit,
    Cslib.Complexity.PolynomialEncoding.StreamScan.unframeBits_encode, verify]

/-! ### Membership in NP -/

/-- On an input that decodes as an instance `i`, the verifier reads the encoding of a certificate
`c` as `check i c`. -/
private theorem verify_encode {x : List Bool} {i : PartialOrderDimensionInstance}
    (hx : bitDecode x = some i) (c : Certificate) : verify (x, bitEncode c) = check i c := by
  rw [← checkRaw_eq hx (bitDecode_bitEncode c)]
  simp [verify, hx]

/-- **PARTIAL ORDER DIMENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialOrderDimension_mem_NP :
    partialOrderDimensionDec ∈ Cslib.Complexity.NP := by
  classical
  refine ⟨Polynomial.C 8 * (Polynomial.X + 1) ^ 4, verify, polyVerify, fun x => ?_⟩
  cases hx : bitDecode (α := PartialOrderDimensionInstance) x with
  | none => simp [partialOrderDimensionDec, hx, verify]
  | some i =>
    obtain ⟨M, K⟩ := i
    simp only [partialOrderDimensionDec, hx, decide_eq_true_eq]
    constructor
    · rintro ⟨hw, k, hk, σ, hσ⟩
      refine ⟨bitEncode (certificateOf M.length k σ), ?_, ?_⟩
      · have hn : M.length ≤ x.length :=
          Cslib.Complexity.PolynomialEncoding.decoded_fst_list_length_le hx
        have hkn : k ≤ M.length ^ 2 := hk.trans hw.2.2.2.2
        have hc := length_certificateOf_le M.length k σ
        simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
          Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_one]
        set X := x.length
        have hk' : k + 1 ≤ (X + 1) ^ 2 := by nlinarith
        have h₁ : 2 * M.length + 1 ≤ 2 * (X + 1) := by omega
        have h₂ : (k + 1) * (2 * M.length + 1) ≤ (X + 1) ^ 2 * (2 * (X + 1)) :=
          Nat.mul_le_mul hk' h₁
        have h₃ : M.length * (2 * ((k + 1) * (2 * M.length + 1)) + 1) ≤
            (X + 1) * (2 * ((X + 1) ^ 2 * (2 * (X + 1))) + 1) :=
          Nat.mul_le_mul (by omega) (by omega)
        have h₄ : (X + 1) * (2 * ((X + 1) ^ 2 * (2 * (X + 1))) + 1) + 2 * (X + 1) ≤
            8 * (X + 1) ^ 4 := by
          have : 1 ≤ X + 1 := by omega
          nlinarith [pow_le_pow_left₀ (Nat.zero_le _) this 3]
        omega
      · rw [verify_encode hx]
        exact check_complete hw hk hσ
    · rintro ⟨w, -, hv⟩
      simp only [verify, hx, Option.isSome_some, Bool.true_and, Bool.and_eq_true] at hv
      obtain ⟨hwd, hc⟩ := hv
      obtain ⟨c, hc'⟩ := Option.isSome_iff_exists.mp hwd
      rw [checkRaw_eq hx hc'] at hc
      exact check_sound hc

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension
