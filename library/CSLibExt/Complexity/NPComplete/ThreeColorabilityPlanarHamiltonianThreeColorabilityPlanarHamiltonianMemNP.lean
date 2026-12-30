/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianDefs
import CSLibExt.Computability.Complexity.PolynomialEncoding.BinaryNatGcd
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawFunProp
import CSLibExt.Computability.Complexity.PolynomialEncoding.PolyRawLists
import CSLibExt.Computability.Complexity.PolynomialEncoding.TypedVerifier
import MathlibExt.GraphTheory.HamiltonianBook.Equivalence

/-!
# 3-COLORABILITY on planar Hamiltonian graphs belongs to NP

This module proves `threeColorabilityPlanarHamiltonian_mem_NP`: the decision problem
`threeColorabilityPlanarHamiltonianDec` belongs to NP.

Planarity is given by a straight-line drawing with real coordinates, which a certificate cannot
list. The certificate describes a two-page book embedding instead: the vertices in a line, the
spine, and each edge on one of two pages, so that no two edges of a page cross. A finite Hamiltonian
simple graph is planar exactly when it has a two-page book embedding
(`MathlibExt.GraphTheory.HamiltonianBook.planar_iff_book`).

A certificate of an instance `(n, E, K)` consists of a list `t` of `n` triples and a list `A` of
pairs. The triple at place `v` of `t` gives the color of the vertex `v`, its position on the spine
and the vertex at place `v` of a Hamiltonian cycle. An edge is on the first page when `A` lists it,
in one of its two orientations, and on the second page otherwise. The verifier `check` works on the
decoded instance and certificate. An instance with an accepted certificate is a yes-instance
(`sound`), and a yes-instance whose encoding has length `s` has an accepted certificate of encoded
length at most `42 s ^ 2 + 21 s + 1` (`complete`). As `check` runs in polynomial time (`polyCheck`),
`Cslib.Complexity.PolynomialEncoding.mem_NP_of_polyRaw` gives membership in NP.

Source: proof of membership in NP derived here for the problem stated in
`WantedExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonianWanted` (M. R. Garey and
D. S. Johnson, *Computers and Intractability: A Guide to the Theory of NP-Completeness*, W. H.
Freeman (1979), problem [GT4] GRAPH K-COLORABILITY (not read; unverified); D. Cavallaro,
*Hamiltonicity and the computational complexity of graph problems*, Bachelor thesis, Technische
Universität Berlin (2019), Theorem 4.5 and Lemma 4.6 (not read; unverified); D. P. Dailey,
"Uniqueness of colorability and colorability of planar 4-regular graphs are NP-complete",
Discrete Mathematics 30(3) (1980), 289–293 (not read; unverified); ISGCI, *Information System on
Graph Classes and their Inclusions*, class `gc_1294` (not read; unverified)).
-/

namespace MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian

open BitstringEncoding Computability ComplexityTheory
open Cslib.Complexity.PolynomialEncoding FrameLoop
open GraphColoring (GraphColoringInstance Graph GraphColoringFeasible)
open MathlibExt.GraphTheory.HamiltonianBook (planar_iff_book)
open SimpleGraph (isHamiltonian_iff_cycleGraph_isContained cycleGraph_adj')

/-! ### The verifier -/

-- Whether `L` lists the pair `(u, v)` or the pair `(v, u)`.
private def link (L : List (ℕ × ℕ)) (u v : ℕ) : Bool :=
  decide ((u, v) ∈ L) || decide ((v, u) ∈ L)

-- The verifier on an instance `(n, E, K)` and a certificate `(t, A)`. It tests that
-- * `(n, E, K)` is a well-formed instance of GRAPH K-COLORABILITY with `K = 3` and `n ≥ 3`, and `t`
--   has length `n`;
-- * the colors, the first entries of `t`, are below 3 and differ at the two ends of an edge;
-- * the last entries of `t` are vertices, are distinct, and are adjacent at consecutive places and
--   at the last and the first place;
-- * the positions on the spine, the middle entries of `t`, are distinct, and edges `uv` and `xy`
--   for which `u`, `x`, `v`, `y` have increasing positions are on different pages, where `uv` is on
--   the first page when `A` lists `(u, v)` or `(v, u)`.
private def check (z : GraphColoringInstance × List (ℕ × ℕ × ℕ) × List (ℕ × ℕ)) : Bool :=
  let n := z.1.1
  let E := z.1.2.1
  let row v := z.2.1.getD v (0, 0, 0)
  let V := List.range z.2.1.length
  decide (E.dedup = E) && (E.all fun e => decide (e.1 < n) && decide (e.2 < n) &&
      !decide (e.1 = e.2) && !decide ((e.2, e.1) ∈ E)) &&
    decide (z.1.2.2 = 3) && decide (z.2.1.length = n) && decide (2 < n) &&
    V.all fun u => decide ((row u).1 < 3) && decide ((row u).2.2 < n) &&
      link E (row u).2.2 (row ((u + 1) % n)).2.2 &&
      V.all fun v => (!link E u v || !decide ((row u).1 = (row v).1)) &&
        (decide (u = v) || !decide ((row u).2.1 = (row v).2.1) &&
          !decide ((row u).2.2 = (row v).2.2)) &&
        V.all fun x => V.all fun y => !(link E u v && link E x y &&
          decide ((row u).2.1 < (row x).2.1) && decide ((row x).2.1 < (row v).2.1) &&
          decide ((row v).2.1 < (row y).2.1) && decide (link z.2.2 u v = link z.2.2 x y))

attribute [local fun_prop] BinaryNatGcd.mod2 in
private theorem polyCheck : PolyRaw check := by
  unfold check link
  dsimp only
  fun_prop

private theorem link_comm (L : List (ℕ × ℕ)) (u v : ℕ) : link L u v = link L v u := Bool.or_comm ..

private theorem adj_iff {i : GraphColoringInstance} (h : GraphColoring.WellFormed i)
    (u v : Fin i.1) : (Graph i).Adj u v ↔ link i.2.1 u v = true := by
  rw [Graph, Cslib.Complexity.Karp.edgeGraph, SimpleGraph.fromRel_adj, link, Bool.or_eq_true,
    decide_eq_true_eq, decide_eq_true_eq]
  refine and_iff_right_of_imp ?_
  rintro (he | he) rfl <;> exact (h.2 _ he).2.2.1 rfl

/-! ### Soundness -/

private theorem sound (i : GraphColoringInstance) (b : List (ℕ × ℕ × ℕ) × List (ℕ × ℕ))
    (h : check (i, b) = true) : WellFormed i ∧ GraphColoringFeasible i := by
  obtain ⟨n, E, K⟩ := i
  obtain ⟨t, A⟩ := b
  simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_iff_not, decide_eq_true_eq,
    List.all_eq_true, List.mem_range, List.dedup_eq_self, and_assoc] at h
  obtain ⟨hE, hE', rfl, rfl, hn, h⟩ := h
  have hw : GraphColoring.WellFormed (t.length, E, 3) := ⟨hE, hE'⟩
  have adj := adj_iff hw
  have hH : (Graph (t.length, E, 3)).IsHamiltonian := by
    refine (isHamiltonian_iff_cycleGraph_isContained (by rwa [Fintype.card_fin])).mpr ?_
    rw [Fintype.card_fin]
    have : NeZero t.length := ⟨by omega⟩
    have next (u v : Fin t.length) (huv : (v - u).val = 1) : v.val = (u + 1) % t.length := by
      rw [← huv, ← Fin.val_add, add_sub_cancel]
    refine ⟨⟨⟨fun u => ⟨_, (h u u.2).2.1⟩, fun {u v} huv => (adj _ _).mpr ?_⟩, fun u v he => ?_⟩⟩
    · rcases cycleGraph_adj'.mp huv with he | he
      · rw [link_comm]
        simpa only [next _ _ he] using (h v v.2).2.2.1
      · simpa only [next _ _ he] using (h u u.2).2.2.1
    · by_contra hne
      exact (((h u u.2).2.2.2 v v.2).2.1.resolve_left fun hv => hne (Fin.ext hv)).2
        (congrArg Fin.val he)
  refine ⟨⟨hw, rfl, (planar_iff_book hH).mpr ?_, hn, hH⟩,
    ⟨SimpleGraph.Coloring.mk (fun v => ⟨_, (h v v.2).1⟩) fun {u v} huv he => ?_⟩⟩
  · refine ⟨fun v => (t.getD v (0, 0, 0)).2.1, fun u v he => ?_, fun e => finTwoEquiv.symm
      (Sym2.lift ⟨fun u v : Fin t.length => link A u v, fun u v => link_comm A u v⟩ e.1), ?_⟩
    · by_contra hne
      exact (((h u u.2).2.2.2 v v.2).2.1.resolve_left fun hv => hne (Fin.ext hv)).1 he
    · rintro ⟨e, he⟩ ⟨f, hf⟩ ⟨u, v, x, y, hu, hv, huv, hx, hy, hxy, hc⟩ hp
      obtain rfl := (Sym2.mem_and_mem_iff huv).mp ⟨hu, hv⟩
      obtain rfl := (Sym2.mem_and_mem_iff hxy).mp ⟨hx, hy⟩
      have hp := finTwoEquiv.symm.injective hp
      have he := (adj _ _).mp he
      have hf := (adj _ _).mp hf
      rcases hc with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
      · exact ((h u u.2).2.2.2 v v.2).2.2 x x.2 y y.2 ⟨he, hf, h₁, h₂, h₃, hp⟩
      · exact ((h x x.2).2.2.2 y y.2).2.2 u u.2 v v.2 ⟨hf, he, h₁, h₂, h₃, hp.symm⟩
  · exact ((h u u.2).2.2.2 v v.2).1.resolve_left (not_not.mpr ((adj _ _).mp huv))
      (congrArg Fin.val he)

/-! ### Completeness -/

-- A yes-instance `i` has an accepted certificate, with an encoding of length at most
-- `42 s ^ 2 + 21 s + 1`, where `s` is the length of the encoding of `i`.
private theorem complete (i : GraphColoringInstance)
    (h : WellFormed i ∧ GraphColoringFeasible i) :
    ∃ b, check (i, b) = true ∧ (bitEncode b).length ≤
      (42 * Polynomial.X ^ 2 + 21 * Polynomial.X + 1 : Polynomial ℕ).eval (bitEncode i).length := by
  classical
  obtain ⟨n, E, K⟩ := i
  obtain ⟨⟨hw, hK, hP, hn, hH⟩, ⟨c⟩⟩ := h
  dsimp only at hK hn c
  subst hK
  have adj := adj_iff hw
  have : NeZero n := ⟨by omega⟩
  obtain ⟨pos, hpos, page, hpage⟩ := (planar_iff_book hH).mp hP
  obtain ⟨f⟩ := (isHamiltonian_iff_cycleGraph_isContained (by rwa [Fintype.card_fin])).mp hH
  rw [Fintype.card_fin] at f
  -- The number of vertices before a vertex on the spine, which is below `n`.
  let s := (Finset.univ.map ⟨pos, hpos⟩).orderIsoOfFin (k := n) (by simp)
  let p (v : Fin n) : Fin n := s.symm ⟨pos v, by simp⟩
  have hp (u v : Fin n) : p u < p v ↔ pos u < pos v := s.symm.lt_iff_lt
  have hp' (u v : Fin n) (h : (p u).val = p v) : u = v :=
    hpos (congrArg Subtype.val (s.symm.injective (Fin.ext h)))
  let A := E.filter fun e => ∃ (u v : Fin n) (h : (Graph (n, E, 3)).Adj u v),
    e = (u.val, v.val) ∧ finTwoEquiv (page ⟨s(u, v), h⟩) = true
  have hA (u v : Fin n) (h : (Graph (n, E, 3)).Adj u v) :
      link A u v = finTwoEquiv (page ⟨s(u, v), h⟩) := by
    rw [Bool.eq_iff_iff]
    simp only [link, A, Bool.or_eq_true, decide_eq_true_eq, List.mem_filter, Prod.mk.injEq]
    constructor
    · rintro (⟨-, a, b, h', ⟨ha, hb⟩, hc⟩ | ⟨-, a, b, h', ⟨ha, hb⟩, hc⟩) <;>
        obtain rfl := Fin.ext ha <;> obtain rfl := Fin.ext hb
      · exact hc
      · simpa only [Sym2.eq_swap] using hc
    · intro hc
      rcases h.2 with he | he
      · exact .inl ⟨he, u, v, h, ⟨rfl, rfl⟩, hc⟩
      · exact .inr ⟨he, v, u, h.symm, ⟨rfl, rfl⟩, by simpa only [Sym2.eq_swap] using hc⟩
  let t := List.ofFn fun v : Fin n => ((c v).val, (p v).val, (f v).val)
  have ht : t.length = n := List.length_ofFn
  have row (v : Fin n) : t.getD v (0, 0, 0) = ((c v).val, (p v).val, (f v).val) := by simp [t]
  have next (v : Fin n) : (v.val + 1) % n = (v + 1 : Fin n).val := by simp [Fin.val_add]
  have all {P : ℕ → Prop} (h : ∀ v : Fin n, P v) (v : ℕ) (hv : v < n) : P v := h ⟨v, hv⟩
  refine ⟨(t, A), ?_, ?_⟩
  · simp only [check, Bool.and_eq_true, Bool.or_eq_true, Bool.not_iff_not, decide_eq_true_eq,
      List.all_eq_true, List.mem_range, List.dedup_eq_self, and_assoc, ht]
    refine ⟨hw.1, hw.2, trivial, trivial, hn, all fun u => ?_⟩
    simp only [next, row]
    refine ⟨(c u).2, (f u).2, (adj _ _).mp (f.toHom.map_rel (cycleGraph_adj'.mpr (.inr ?_))),
      all fun v => ?_⟩
    · rw [add_sub_cancel_left, Fin.val_one', Nat.mod_eq_of_lt (by omega)]
    simp only [row]
    refine ⟨?_, ?_, all fun x => all fun y => ?_⟩
    · exact or_iff_not_imp_left.mpr fun h he =>
        c.valid ((adj u v).mpr (not_not.mp h)) (Fin.ext he)
    · exact or_iff_not_imp_left.mpr fun h => ⟨fun he => h (congrArg Fin.val (hp' _ _ he)),
        fun he => h (congrArg Fin.val (f.injective (Fin.ext he)))⟩
    · simp only [row]
      rintro ⟨huv, hxy, h₁, h₂, h₃, h₄⟩
      have huv := (adj u v).mpr huv
      have hxy := (adj x y).mpr hxy
      rw [hA _ _ huv, hA _ _ hxy] at h₄
      exact hpage ⟨_, huv⟩ ⟨_, hxy⟩ ⟨u, v, x, y, Sym2.mem_mk_left .., Sym2.mem_mk_right .., huv.ne,
        Sym2.mem_mk_left .., Sym2.mem_mk_right .., hxy.ne,
        .inl ⟨(hp _ _).mp h₁, (hp _ _).mp h₂, (hp _ _).mp h₃⟩⟩ (finTwoEquiv.injective h₄)
  · -- Every vertex of a Hamiltonian graph on at least two vertices lies on an edge.
    have hlen : n ≤ 2 * E.length := by
      have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
      have hsub : List.range n ⊆ E.map Prod.fst ++ E.map Prod.snd := fun v hv => by
        obtain ⟨w, -, he | he⟩ := hH.connected.preconnected.exists_adj_of_nontrivial
          (⟨v, List.mem_range.mp hv⟩ : Fin n)
        · exact List.mem_append_left _ (List.mem_map.mpr ⟨_, he, rfl⟩)
        · exact List.mem_append_right _ (List.mem_map.mpr ⟨_, he, rfl⟩)
      have := (List.subperm_of_subset List.nodup_range hsub).length_le
      simp only [List.length_range, List.length_append, List.length_map] at this
      omega
    have h₁ := PolyRaw.length_encode_list_le t (5 * (bitEncode n).length + 2) fun x hx => by
      obtain ⟨v, rfl⟩ := List.mem_ofFn.mp hx
      have hc := PolyRaw.length_encode_nat_mono (b := n) ((c v).2.le.trans hn)
      have hv := PolyRaw.length_encode_nat_mono (b := n) (p v).2.le
      have hf := PolyRaw.length_encode_nat_mono (b := n) (f v).2.le
      simp only [PolyRaw.length_encode_prod]
      omega
    have h₂ := PolyRaw.length_encode_list_le A (bitEncode E).length fun x hx =>
      PolyRaw.length_encode_mem_le (List.mem_of_mem_filter hx)
    have h₃ := PolyRaw.length_le_encode_list E
    replace h₁ := h₁.trans (Nat.mul_le_mul_right _
      (ht.trans_le (hlen.trans (Nat.mul_le_mul_left 2 h₃))))
    replace h₂ := h₂.trans (Nat.mul_le_mul_right _ ((List.length_filter_le ..).trans h₃))
    simp only [PolyRaw.length_encode_prod, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_ofNat, Polynomial.eval_one]
    nlinarith

/-- **3-COLORABILITY on planar Hamiltonian graphs belongs to NP.** A yes-instance has a
polynomially bounded certificate checkable in polynomial time. -/
public theorem threeColorabilityPlanarHamiltonian_mem_NP :
    threeColorabilityPlanarHamiltonianDec ∈ Cslib.Complexity.NP := by
  have cn := polyCanonical_nat
  have dn := polyDecodable_nat
  have ce := polyCanonical_list (polyCanonical_prod cn cn)
  have de := polyDecodable_list (polyDecodable_prod dn dn)
  refine mem_NP_of_polyRaw (polyCanonical_prod cn (polyCanonical_prod ce cn))
    (polyDecodable_prod dn (polyDecodable_prod de dn))
    (polyCanonical_prod (polyCanonical_list (polyCanonical_prod cn (polyCanonical_prod cn cn))) ce)
    (polyDecodable_prod (polyDecodable_list (polyDecodable_prod dn (polyDecodable_prod dn dn))) de)
    (P := fun i => WellFormed i ∧ GraphColoringFeasible i) (fun x => ?_) polyCheck sound _ complete
  cases h : bitDecode (α := GraphColoringInstance) x <;>
    simp [threeColorabilityPlanarHamiltonianDec, h]

end MetaMathlibExt.Complexity.NPComplete.ThreeColorabilityPlanarHamiltonian
