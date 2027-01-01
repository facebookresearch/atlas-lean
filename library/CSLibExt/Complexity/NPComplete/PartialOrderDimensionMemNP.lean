/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Complexity.NPComplete.PartialOrderDimensionDefs
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import CSLibExt.Computability.Complexity.PolyTimeKit.Bounds

/-!
# PARTIAL ORDER DIMENSION belongs to NP

An instance `(M, K)` is the adjacency matrix `M` of a digraph on the vertices `0, …, n - 1`, with
`n` the number of rows of `M`, and a bound `K`. A certificate `(N, Q)` lists, for each vertex `u`
in turn, an entry `(iᵤ, rᵤ)`: an index `iᵤ` and the list `rᵤ` of the positions
`(σ₀ u, …, σ_{k-1} u)` of `u` in `k` linear orderings. The check `check` asks that

* `N = n`, `0 < K ≤ n²` and the indices in `Q` are exactly `0, …, n - 1` in order;
* every position list has between `1` and `K` positions, each below `N`;
* the position lists of two entries with different indices have the same length and differ at
  every place;
* `M` has one row for each entry of `Q`, each row has one bit for each entry of `Q`, and the bit of
  row `u` at column `v` is `true` exactly when `rᵤ` and `rᵥ` have the same length and every
  position of `rᵤ` is below the position of `rᵥ` at the same place.

Then the matrix is square and the `j`-th positions of the vertices form a permutation `σⱼ` of the
vertices, so `(u, v)` is an arc exactly when `σⱼ u < σⱼ v` for each `j`; acyclicity and
transitivity follow from that since `k ≥ 1`.

* `check_sound`, `check_complete`: a passing certificate gives a well-formed instance of
  dimension at most `K`, and a well-formed instance with a realizer of `k ≤ K` orderings passes
  the certificate `certificateOf` of the realizer. That certificate has at most
  `2n + 1 + n (2 (k + 1) (2n + 1) + 1)` bits (`length_certificateOf_le`). Since `k ≤ K ≤ n²`
  and the encoded instance has length `x ≥ n`, replacing `n` by `x` and `k` by `x²` gives a
  polynomial upper bound.
* `partialOrderDimension_mem_NP`: the polynomial-time check on decoded values gives membership
  in NP by `Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw`.

Source: derived here.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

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
  decide (i.1.length = c.1) && decide (0 < i.2) && decide (i.2 ≤ i.1.length ^ 2) &&
    decide (c.2.map Prod.fst = List.range i.1.length) &&
    c.2.all (fun q => decide (0 < q.2.length) && decide (q.2.length ≤ i.2)) &&
    c.2.all (fun q => q.2.all fun r => decide (r < c.1)) &&
    c.2.all (fun q => c.2.all fun q' => pairOk q q') &&
    (i.1.zip c.2).all fun p => rowOk c.2 p.1 p.2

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
  obtain ⟨⟨⟨⟨⟨⟨⟨hMN, hK0⟩, hKle⟩, hindices⟩, hR⟩, hrank⟩, hpair⟩, hrows⟩ := h
  -- One entry for each vertex, with its own index.
  simp only [List.ext_getElem_iff, List.length_map, List.length_range, List.getElem_map,
    List.getElem_range] at hindices
  obtain ⟨hQn, hindices⟩ := hindices
  have hQpos : 0 < Q.length := by simpa [hQn, Nat.pow_pos_iff] using hK0.trans_le hKle
  have hidx (u : ℕ) (hu : u < Q.length) : Q[u].1 = u := hindices u hu (by omega)
  -- Two different vertices have position lists of the same length that differ at every place.
  have hdiff : ∀ (u v : ℕ) (hu : u < Q.length) (hv : v < Q.length), u ≠ v →
      Q[u].2.length = Q[v].2.length ∧
        ∀ j (hj : j < Q[u].2.length) (hj' : j < Q[v].2.length), Q[u].2[j] ≠ Q[v].2[j] := by
    intro u v hu hv hne
    have hp := List.all_eq_true.mp (List.all_eq_true.mp hpair _ (List.getElem_mem hu)) _
      (List.getElem_mem hv)
    simp only [pairOk, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hidx] at hp
    obtain ⟨hl, hp⟩ := hp.resolve_left hne
    refine ⟨hl, fun j hj hj' => ?_⟩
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
    simpa only [Bool.and_eq_true, decide_eq_true_eq, hk] using this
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
  refine ⟨⟨hsq, fun v hv => lt_irrefl _ (hup v v hv), fun u v w huv hvw => ?_, hK0, hKle⟩,
    k, hk1.2, σ, hσ⟩
  exact (hσ u w).mpr fun j => ((hσ u v).mp huv j).trans ((hσ v w).mp hvw j)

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
  have hnpos : 0 < M.length := by simpa [Nat.pow_pos_iff] using hK0.trans_le hKn
  -- At least one ordering: with none, every vertex would be an arc to itself.
  have hk1 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with h0 | h0
    · subst h0
      exact absurd (Relation.TransGen.single ((hσ ⟨0, hnpos⟩ ⟨0, hnpos⟩).mpr fun j => j.elim0))
        (hacyc ⟨0, hnpos⟩)
    · exact h0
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
  refine ⟨⟨⟨⟨⟨⟨⟨trivial, hK0⟩, hKn⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · simp [List.ext_getElem_iff, hQ]
  · intro q hq
    obtain ⟨u, rfl⟩ := hmemQ q hq
    simpa only [List.length_ofFn] using And.intro hk1 hk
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

/-! ### Encoding length of the witness constructed from a realizer -/

private theorem length_certificateOf_le (n k : ℕ) (σ : Fin k → Equiv.Perm (Fin n)) :
    (bitEncode (certificateOf n k σ)).length ≤
      2 * n + 1 + n * (2 * ((k + 1) * (2 * n + 1)) + 1) := by
  have hsize (m : ℕ) (hm : m ≤ n) : (bitEncode m).length ≤ n := by
    rw [BinaryNatEncoding.length_bitEncode]
    exact (Cslib.Complexity.PolyTimeKit.size_le_self m).trans hm
  have hfield (m : ℕ) (hm : m ≤ n) : 2 * (bitEncode m).length + 1 ≤ 2 * n + 1 :=
    Nat.succ_le_succ (Nat.mul_le_mul_left 2 (hsize m hm))
  let Q := List.ofFn fun u : Fin n =>
    ((u : ℕ), List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ))
  have hq : ∀ q ∈ Q, (bitEncode q).length ≤ (k + 1) * (2 * n + 1) := by
    intro q hq
    obtain ⟨u, rfl⟩ := List.mem_ofFn.mp hq
    have hr := PolyRaw.length_encode_list_le
      (List.ofFn fun j : Fin k => ((σ j u : Fin n) : ℕ)) n fun a ha => by
        obtain ⟨j, rfl⟩ := List.mem_ofFn.mp ha
        exact hsize _ (σ j u).isLt.le
    simp only [List.length_ofFn] at hr
    rw [PolyRaw.length_encode_prod, Nat.add_mul, Nat.one_mul, Nat.add_comm (k * _)]
    exact Nat.add_le_add (hfield u u.isLt.le) hr
  change (bitEncode (n, Q)).length ≤ _
  rw [PolyRaw.length_encode_prod]
  refine Nat.add_le_add (hfield n le_rfl) ?_
  simpa [Q] using PolyRaw.length_encode_list_le Q _ hq

/-! ### Membership in NP -/

attribute [local fun_prop] PolyRaw.le PolyRaw.zip

open Polynomial (X)

/-- **PARTIAL ORDER DIMENSION belongs to NP.** A yes-instance has a polynomially bounded
certificate checkable in polynomial time. -/
public theorem partialOrderDimension_mem_NP :
    partialOrderDimensionDec ∈ Cslib.Complexity.NP := by
  have hV : PolyRaw (fun z : PartialOrderDimensionInstance × Certificate => check z.1 z.2) := by
    simp only [check, pairOk, rowOk, allLt, sq, Bool.beq_eq_decide_eq]
    fun_prop
  refine mem_NP_of_polyRaw
    (polyCanonical_prod (polyCanonical_list (polyCanonical_list polyCanonical_bool))
      polyCanonical_nat)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_list polyDecodable_bool))
      polyDecodable_nat)
    (polyCanonical_prod polyCanonical_nat (polyCanonical_list (polyCanonical_prod
      polyCanonical_nat (polyCanonical_list polyCanonical_nat))))
    (polyDecodable_prod polyDecodable_nat (polyDecodable_list (polyDecodable_prod
      polyDecodable_nat (polyDecodable_list polyDecodable_nat))))
    (P := fun i => WellFormed i ∧ PartialOrderDimensionFeasible i) (fun x => ?_) hV
    (fun _ _ h => check_sound h) (2 * X + 1 + X * (2 * ((X ^ 2 + 1) * (2 * X + 1)) + 1)) ?_
  · cases hx : bitDecode (α := PartialOrderDimensionInstance) x <;>
      simp [partialOrderDimensionDec, hx]
  · rintro ⟨M, K⟩ ⟨hw, k, hk, σ, hσ⟩
    refine ⟨certificateOf M.length k σ, check_complete hw hk hσ,
      (length_certificateOf_le _ _ σ).trans ?_⟩
    have hn : M.length ≤ (bitEncode (M, K)).length :=
      (PolyRaw.length_le_encode_list M).trans (PolyRaw.length_encode_fst_le (M, K))
    have hk' : k ≤ (bitEncode (M, K)).length ^ 2 :=
      hk.trans (hw.2.2.2.2.trans (Nat.pow_le_pow_left hn 2))
    simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X,
      Polynomial.eval_ofNat, Polynomial.eval_one]
    gcongr

end MetaMathlibExt.Complexity.NPComplete.PartialOrderDimension
