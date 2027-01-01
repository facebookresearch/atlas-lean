/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartiteDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier

/-!
# INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP

This module proves `intervalEdgeColorabilityBipartite_mem_NP`.

A certificate for an instance `(n, E)` is a pair `(S, L)`:

* `S` is a list of natural numbers; every edge of `E` must have exactly one endpoint in `S`;
* `L` lists the edges of `E` in order, each with a color.

The test `check` on the decoded data asks that `E` is a simple edge list on `0, …, n - 1`, that
`S` and `L` are as above, that `L` is nonempty, and that every positive color of a record of `L`
is one more than the color of some record. For any two records of `L` with a common endpoint `w`,
it asks that equal colors belong to the same edge, and that if the first color is smaller than the
second, then some record at `w` has the color one above the first. Going up or down one color at a
time, these conditions say that the colors in use are `0, …, t - 1` for some `t ≥ 1` and that the
colors at each vertex are consecutive. The test is a list program, so
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` applies.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite

open MetaMathlibExt BitstringEncoding
open Cslib.Complexity.PolynomialEncoding Cslib.Complexity.PolynomialEncoding.FrameLoop

/-! ### The check on decoded data -/

/-- The edge `e` has the endpoint `w`. -/
private def inc (e : ℕ × ℕ) (w : ℕ) : Bool := decide (w = e.1) || decide (w = e.2)

/-- The check of a certificate `(S, L)` for an instance `(n, E)`. -/
private def check (z : (ℕ × List (ℕ × ℕ)) × List ℕ × List ((ℕ × ℕ) × ℕ)) : Bool :=
  decide (z.1.2.dedup = z.1.2) &&
  (z.1.2.all fun e => decide (e.1 < z.1.1) && decide (e.2 < z.1.1) && !decide (e.1 = e.2) &&
    !decide ((e.2, e.1) ∈ z.1.2)) &&
  (z.1.2.all fun e => !decide (decide (e.1 ∈ z.2.1) = decide (e.2 ∈ z.2.1))) &&
  decide (z.2.2.map (fun l => l.1) = z.1.2) && !z.2.2.isEmpty &&
  (z.2.2.all fun l => decide (l.2 = 0) || z.2.2.any fun m => decide (m.2 + 1 = l.2)) &&
  z.2.2.all fun l => z.2.2.all fun m => [l.1.1, l.1.2].all fun w => !inc m.1 w ||
    (!decide (l.2 = m.2) || decide (l.1 = m.1)) &&
    (!decide (l.2 < m.2) || z.2.2.any fun q => inc q.1 w && decide (q.2 = l.2 + 1))

private theorem polyRaw_check : PolyRaw check := by
  unfold check inc
  fun_prop

/-- The conditions that `check` tests, as a proposition. -/
private theorem check_iff {n : ℕ} {E : List (ℕ × ℕ)} {S : List ℕ} {L : List ((ℕ × ℕ) × ℕ)} :
    check ((n, E), S, L) = true ↔
      (E.Nodup ∧ ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) ∧
      (∀ e ∈ E, ¬(e.1 ∈ S ↔ e.2 ∈ S)) ∧ L.map Prod.fst = E ∧ L ≠ [] ∧
      (∀ l ∈ L, l.2 = 0 ∨ ∃ m ∈ L, m.2 + 1 = l.2) ∧
      ∀ l ∈ L, ∀ m ∈ L, ∀ w, (w = l.1.1 ∨ w = l.1.2) → (w = m.1.1 ∨ w = m.1.2) →
        (l.2 = m.2 → l.1 = m.1) ∧
        (l.2 < m.2 → ∃ q ∈ L, (w = q.1.1 ∨ w = q.1.2) ∧ q.2 = l.2 + 1) := by
  simp only [check, inc, Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', List.all_eq_true,
    List.any_eq_true, decide_eq_true_eq, decide_eq_false_iff_not, List.dedup_eq_self,
    decide_eq_decide, List.isEmpty_eq_false_iff, List.mem_cons, List.not_mem_nil, or_false,
    Bool.or_eq_false_iff, and_assoc, ne_eq, ← not_or, ← imp_iff_not_or]

/-! ### The graph -/

/-- The edge of the graph of `(n, E)` given by an entry of `E`, where every entry of `E` has two
distinct endpoints below `n` and its reversal is not in `E`. -/
private def edgeOf {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) (p : {p // p ∈ E}) :
    (Graph (n, E)).edgeSet :=
  ⟨s(⟨p.1.1, (hE _ p.2).1⟩, ⟨p.1.2, (hE _ p.2).2.1⟩), by
    simpa [Graph, Cslib.Complexity.Karp.edgeGraph] using ⟨(hE _ p.2).2.2.1, Or.inl p.2⟩⟩

private theorem mem_edgeOf {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) (p : {p // p ∈ E})
    (v : Fin n) : v ∈ (edgeOf hE p : Sym2 (Fin n)) ↔ v.val = p.1.1 ∨ v.val = p.1.2 := by
  simp [edgeOf, Fin.ext_iff]

/-- If every entry of `E` has two distinct endpoints below `n` and its reversal is not in `E`, then
sending an entry to its edge is a bijection from the entries of `E` to the edges of the graph of
`(n, E)`. -/
private theorem edgeOf_bijective {n : ℕ} {E : List (ℕ × ℕ)}
    (hE : ∀ e ∈ E, e.1 < n ∧ e.2 < n ∧ e.1 ≠ e.2 ∧ (e.2, e.1) ∉ E) :
    Function.Bijective (edgeOf hE) := by
  refine ⟨fun ⟨⟨a, b⟩, hp⟩ ⟨⟨a', b'⟩, hp'⟩ h => ?_, ?_⟩
  · simp only [edgeOf, Subtype.mk.injEq, Sym2.eq_iff, Fin.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rfl
    · exact absurd hp' (hE _ hp).2.2.2
  · rintro ⟨e, he⟩
    induction e using Sym2.inductionOn with
    | _ u v =>
      have hadj : u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ E ∨ ((v : ℕ), (u : ℕ)) ∈ E) := he
      rcases hadj.2 with h | h
      · exact ⟨⟨_, h⟩, rfl⟩
      · exact ⟨⟨_, h⟩, Subtype.ext Sym2.eq_swap⟩

/-! ### Soundness and completeness -/

private theorem sound {i : IntervalEdgeColorabilityBipartiteInstance}
    {z : List ℕ × List ((ℕ × ℕ) × ℕ)} (h : check (i, z) = true) :
    WellFormed i ∧ IntervalEdgeColorabilityBipartiteFeasible i := by
  obtain ⟨n, E⟩ := i
  obtain ⟨S, L⟩ := z
  obtain ⟨⟨hnd, hE⟩, hS, rfl, hne, hdown, hpair⟩ := check_iff.1 h
  refine ⟨⟨⟨hnd, hE⟩, ?_⟩, ?_⟩
  · refine (SimpleGraph.Coloring.mk (fun v : Fin n => decide (v.val ∈ S)) ?_).colorable
    intro u v huv heq
    have hadj : u ≠ v ∧ (((u : ℕ), (v : ℕ)) ∈ L.map Prod.fst ∨
      ((v : ℕ), (u : ℕ)) ∈ L.map Prod.fst) := huv
    rw [decide_eq_decide] at heq
    exact hadj.2.elim (fun h => hS _ h heq) fun h => hS _ h heq.symm
  -- The record `r p` of the entry `p`, and the largest color `M`.
  choose r hr hrp using fun p : {p // p ∈ L.map Prod.fst} => List.mem_map.1 p.2
  have hrec : ∀ l (hl : l ∈ L), r ⟨l.1, List.mem_map_of_mem hl⟩ = l := fun l hl =>
    List.inj_on_of_nodup_map hnd (hr _) hl (hrp _)
  obtain ⟨l₀, hl₀, hmax⟩ := L.toFinset.exists_max_image Prod.snd (by simpa using hne)
  simp only [List.mem_toFinset] at hl₀ hmax
  let σ := Equiv.ofBijective _ (edgeOf_bijective hE)
  let col : (Graph (n, L.map Prod.fst)).edgeSet → ℕ := fun e => (r (σ.symm e)).2
  have hσ : ∀ (e : (Graph (n, L.map Prod.fst)).edgeSet) (v : Fin n), v ∈ (e : Sym2 (Fin n)) ↔
      (v.val = (r (σ.symm e)).1.1 ∨ v.val = (r (σ.symm e)).1.2) := fun e v => by
    rw [hrp, ← mem_edgeOf hE]
    exact iff_of_eq (congrArg (v ∈ Subtype.val ·) (σ.apply_symm_apply e).symm)
  have hcol : ∀ l ∈ L, ∃ e, r (σ.symm e) = l := fun l hl =>
    ⟨σ ⟨l.1, List.mem_map_of_mem hl⟩, by rw [σ.symm_apply_apply, hrec l hl]⟩
  let c : (Graph (n, L.map Prod.fst)).lineGraph.Coloring (Fin (l₀.2 + 1)) :=
    SimpleGraph.Coloring.mk (fun e => ⟨col e, Nat.lt_succ_of_le (hmax _ (hr _))⟩) (by
      intro e e' hadj heq
      obtain ⟨hne, v, hv, hv'⟩ := SimpleGraph.lineGraph_adj_iff_exists.1 hadj
      have := (hpair _ (hr _) _ (hr _) v ((hσ e v).1 hv) ((hσ e' v).1 hv')).1 (Fin.mk.inj heq)
      rw [hrp, hrp] at this
      exact hne (σ.symm.injective (Subtype.ext this)))
  refine ⟨l₀.2 + 1, Nat.succ_pos _, c, fun k => ?_, fun v => ⟨?_⟩⟩
  · have hk (d : ℕ) : ∃ l ∈ L, l.2 = l₀.2 - d := by
      induction d with
      | zero => exact ⟨l₀, hl₀, rfl⟩
      | succ d ih =>
        obtain ⟨l, hl, hd⟩ := ih
        rcases hdown l hl with h0 | ⟨m, hm, h1⟩
        · exact ⟨l, hl, by omega⟩
        · exact ⟨m, hm, by omega⟩
    obtain ⟨l, hl, hlk⟩ := hk (l₀.2 - k)
    obtain ⟨e, rfl⟩ := hcol l hl
    exact ⟨e, Fin.ext (hlk.trans (by omega))⟩
  · rintro _ ⟨e, hve, rfl⟩ _ ⟨e', hve', rfl⟩ k ⟨hk, hk'⟩
    have hk : col e ≤ k := hk
    have hk' : k ≤ col e' := hk'
    have hstep (d : ℕ) : col e + d ≤ col e' → ∃ e₁ : (Graph (n, L.map Prod.fst)).edgeSet,
        v ∈ (e₁ : Sym2 (Fin n)) ∧ col e₁ = col e + d := by
      induction d with
      | zero => exact fun _ => ⟨e, hve, rfl⟩
      | succ d ih =>
        intro hd
        obtain ⟨e₁, hv₁, h₁⟩ := ih (by omega)
        obtain ⟨q, hq, hvq, hq₁⟩ := (hpair _ (hr _) _ (hr _) v ((hσ e₁ v).1 hv₁)
          ((hσ e' v).1 hve')).2 (show col e₁ < col e' by omega)
        obtain ⟨e₂, rfl⟩ := hcol q hq
        exact ⟨e₂, (hσ e₂ v).2 hvq, hq₁.trans (congrArg (· + 1) h₁)⟩
    obtain ⟨e₁, hv₁, h₁⟩ := hstep (k - col e) (by omega)
    exact ⟨e₁, hv₁, Fin.ext (h₁.trans (by omega))⟩

/-- A well-formed instance whose graph has an interval coloring has a certificate that passes
`check` and whose encoding has length at most `10 ℓ² + 5 ℓ + 1`, for `ℓ` the length of the
encoded instance. -/
private theorem complete {i : IntervalEdgeColorabilityBipartiteInstance} (hw : WellFormed i)
    (hf : IntervalEdgeColorabilityBipartiteFeasible i) :
    ∃ z, check (i, z) = true ∧
      (bitEncode z).length ≤ 10 * (bitEncode i).length ^ 2 + 5 * (bitEncode i).length + 1 := by
  obtain ⟨n, E⟩ := i
  obtain ⟨⟨hnd, hE⟩, ⟨C⟩⟩ := hw
  obtain ⟨t, ht, c, hsurj, hord⟩ := hf
  dsimp only at hnd hE
  let g : ℕ → Fin 2 := fun v => if h : v < n then C ⟨v, h⟩ else 0
  have hg : ∀ e ∈ E, g e.1 ≠ g e.2 := fun e he => by
    simp only [g, (hE e he).1, (hE e he).2.1, ↓reduceDIte]
    exact C.valid ⟨fun h => (hE e he).2.2.1 (congrArg Fin.val h), Or.inl he⟩
  let S := E.map fun e => if g e.1 = 0 then e.1 else e.2
  let L := E.attach.map fun p => (p.1, (c (edgeOf hE p)).val)
  have hSg : ∀ v ∈ S, g v = 0 := fun v hv => by
    obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
    have := hg e he
    split_ifs <;> omega
  have hSE : ∀ e ∈ E, ¬(e.1 ∈ S ↔ e.2 ∈ S) := fun e he h => by
    have hm : (if g e.1 = 0 then e.1 else e.2) ∈ S := List.mem_map_of_mem he
    have hmem : e.1 ∈ S ∧ e.2 ∈ S := by
      split_ifs at hm
      · exact ⟨hm, h.1 hm⟩
      · exact ⟨h.2 hm, hm⟩
    exact hg e he ((hSg _ hmem.1).trans (hSg _ hmem.2).symm)
  have hLE : L.map Prod.fst = E := by
    simpa [L, Function.comp_def] using E.attach_map_subtype_val
  have hL : ∀ l ∈ L, ∃ p, l = (p.1, (c (edgeOf hE p)).val) := fun l hl => by
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hl
    exact ⟨p, rfl⟩
  have hmem : ∀ e, ∃ l ∈ L, l.2 = (c e).val ∧
      ∀ v : Fin n, v ∈ (e : Sym2 (Fin n)) → v.val = l.1.1 ∨ v.val = l.1.2 := fun e => by
    obtain ⟨p, rfl⟩ := (edgeOf_bijective hE).2 e
    exact ⟨_, List.mem_map_of_mem (List.mem_attach _ p), rfl, fun v => (mem_edgeOf hE p v).1⟩
  have hsur : ∀ k < t, ∃ l ∈ L, l.2 = k := fun k hk => by
    obtain ⟨e, he⟩ := hsurj ⟨k, hk⟩
    obtain ⟨l, hl, h, -⟩ := hmem e
    exact ⟨l, hl, h.trans (congrArg Fin.val he)⟩
  have htE : t ≤ E.length := by
    have h : List.range t ⊆ L.map Prod.snd := fun k hk =>
      List.mem_map.2 (hsur k (List.mem_range.1 hk))
    simpa [L] using (List.nodup_range.subperm h).length_le
  refine ⟨(S, L), check_iff.2 ⟨⟨hnd, hE⟩, hSE, hLE, ?_, ?_, ?_⟩, ?_⟩
  · obtain ⟨l, hl, -⟩ := hsur 0 ht
    exact List.ne_nil_of_mem hl
  · intro l hl
    obtain ⟨p, rfl⟩ := hL l hl
    rcases Nat.eq_zero_or_pos (c (edgeOf hE p)).val with h | h
    · exact Or.inl h
    · obtain ⟨m, hm, h'⟩ := hsur ((c (edgeOf hE p)).val - 1) (by omega)
      exact Or.inr ⟨m, hm, by dsimp only; omega⟩
  · intro l hl m hm w hw hw'
    obtain ⟨p, rfl⟩ := hL l hl
    obtain ⟨p', rfl⟩ := hL m hm
    have hwn : w < n := by
      rcases hw with rfl | rfl
      · exact (hE _ p.2).1
      · exact (hE _ p.2).2.1
    have hv := (mem_edgeOf hE p ⟨w, hwn⟩).2 hw
    have hv' := (mem_edgeOf hE p' ⟨w, hwn⟩).2 hw'
    refine ⟨fun h => ?_, fun h => ?_⟩
    · by_contra hne
      exact c.valid (SimpleGraph.lineGraph_adj_iff_exists.2
        ⟨fun h' => hne (congrArg Subtype.val ((edgeOf_bijective hE).1 h')), _, hv, hv'⟩)
        (Fin.ext h)
    · dsimp only at h
      let k : Fin t := ⟨(c (edgeOf hE p)).val + 1, by omega⟩
      obtain ⟨e, hve, he⟩ := (hord ⟨w, hwn⟩).out ⟨_, hv, rfl⟩ ⟨_, hv', rfl⟩
        (show k ∈ Set.Icc _ _ from ⟨Nat.le_succ _, h⟩)
      obtain ⟨q, hq, hqe, hqv⟩ := hmem e
      exact ⟨q, hq, hqv _ hve, hqe.trans (congrArg Fin.val he)⟩
  · set X := (bitEncode ((n, E) : IntervalEdgeColorabilityBipartiteInstance)).length
    have hEX : (bitEncode E).length ≤ X := PolyRaw.length_encode_snd_le (n, E)
    have hlen : E.length ≤ X := (PolyRaw.length_le_encode_list E).trans hEX
    have heX : ∀ e ∈ E, (bitEncode e).length ≤ X := fun e he =>
      (PolyRaw.length_encode_mem_le he).trans hEX
    have h₁ := PolyRaw.length_encode_list_le S X fun v hv => by
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hv
      refine le_trans ?_ (heX e he)
      split_ifs
      · exact PolyRaw.length_encode_fst_le e
      · exact PolyRaw.length_encode_snd_le e
    have h₂ := PolyRaw.length_encode_list_le L (3 * X + 1) fun l hl => by
      obtain ⟨p, rfl⟩ := hL l hl
      have hs := Nat.size_le.2 (Nat.lt_two_pow_self (n := (c (edgeOf hE p)).val))
      have := heX _ p.2
      rw [PolyRaw.length_encode_prod, BinaryNatEncoding.length_bitEncode]
      dsimp only
      omega
    have hSl : S.length = E.length := by simp [S]
    have hLl : L.length = E.length := by simp [L]
    rw [hSl] at h₁
    rw [hLl] at h₂
    rw [PolyRaw.length_encode_prod]
    dsimp only
    nlinarith [Nat.mul_le_mul_right (2 * X + 1) hlen,
      Nat.mul_le_mul_right (2 * (3 * X + 1) + 1) hlen]

/-- **INTERVAL EDGE-COLORABILITY OF BIPARTITE GRAPHS belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem intervalEdgeColorabilityBipartite_mem_NP :
    intervalEdgeColorabilityBipartiteDec ∈ Cslib.Complexity.NP
    := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have c2 := polyCanonical_prod cn cn
  have d2 := polyDecodable_prod dn dn
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_list c2))
    (polyDecodable_prod dn (polyDecodable_list d2))
    (polyCanonical_prod (polyCanonical_list cn) (polyCanonical_list (polyCanonical_prod c2 cn)))
    (polyDecodable_prod (polyDecodable_list dn) (polyDecodable_list (polyDecodable_prod d2 dn)))
    (P := fun i => WellFormed i ∧ IntervalEdgeColorabilityBipartiteFeasible i) (fun x => ?_)
    polyRaw_check (fun _ _ => sound)
    (Polynomial.C 10 * Polynomial.X ^ 2 + Polynomial.C 5 * Polynomial.X + 1)
    fun i hi => by simpa using complete hi.1 hi.2
  unfold intervalEdgeColorabilityBipartiteDec
  split <;> simp_all

end MetaMathlibExt.Complexity.NPComplete.IntervalEdgeColorabilityBipartite
