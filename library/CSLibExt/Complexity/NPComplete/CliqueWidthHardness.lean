/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Complexity.NPComplete.CliqueWidthDefs
public import CSLibExt.Computability.CookLevin
public import CSLibExt.Computability.Complexity.Defs
import CSLibExt.Complexity.KeyTheorems.PHCollapse
import CSLibExt.Complexity.NPComplete.CliqueWidth.Internal.Encoding
import CSLibExt.Computability.Complexity.DensestKSubgraph.Internal.Hardness.Reduction
import CSLibExt.Computability.Complexity.PolynomialEncoding.LogTwoCeil

/-!
# SAT reduces to CLIQUE-WIDTH

`satDec_polyManyOneRed_cliqueWidth` is a polynomial-time many-one reduction from SAT to
CLIQUE-WIDTH, through CLIQUE.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.NPComplete.CliqueWidth

open MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory
open Cslib.Complexity.Karp Cslib.Complexity.PolynomialEncoding
open Cslib.Complexity.DensestKSubgraph.Internal.CliqueCorrect
open CliqueWidth.Internal

/-! ### The instance for a graph and a clique size -/

-- The pairs of equal or adjacent vertices, in both orders.
private def related (ns : List ℕ) (es : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  ns.map (fun v => (v, v)) ++ (es ++ es.map Prod.swap)

private theorem mem_related {n : ℕ} {es : List (ℕ × ℕ)} {u w : ℕ} :
    (u, w) ∈ related (List.range n) es ↔ (u < n ∧ u = w) ∨ (u, w) ∈ es ∨ (w, u) ∈ es := by
  simp only [related, List.mem_append, List.mem_map, List.mem_range, Prod.mk.injEq]
  constructor
  · rintro (⟨v, hv, rfl, rfl⟩ | h | ⟨e, h, he⟩)
    · exact .inl ⟨hv, rfl⟩
    · exact .inr (.inl h)
    · obtain rfl : e = (w, u) := Prod.swap_eq_iff_eq_swap.mp he
      exact .inr (.inr h)
  · rintro (⟨hu, rfl⟩ | h | h)
    · exact .inl ⟨u, hu, rfl, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr ⟨_, h, rfl⟩)

private theorem related_nodup {ns : List ℕ} {es : List (ℕ × ℕ)} (hn : ns.Nodup) (he : es.Nodup)
    (hlt : ∀ e ∈ es, e.1 < e.2) : (related ns es).Nodup := by
  refine (hn.map fun u v h => congrArg Prod.fst h).append (he.append
    (he.map Prod.swap_injective) fun e h h' => ?_) fun e h h' => ?_
  · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp h'
    exact (hlt _ h).asymm (hlt _ hd)
  · obtain ⟨v, -, rfl⟩ := List.mem_map.mp h
    rcases List.mem_append.mp h' with hv | hv
    · exact (hlt _ hv).ne rfl
    · obtain ⟨d, hd, hv⟩ := List.mem_map.mp hv
      rw [Prod.swap_eq_iff_eq_swap.mp hv] at hd
      exact (hlt _ hd).ne rfl

-- The instance for the clique size `j + 1` on the vertices `0, …, n - 1`.
private def target (n j : ℕ) (es : List (ℕ × ℕ)) : CliqueWidthInstance :=
  let a := 4 * (j * (j + 2))
  let ps := related (List.range n) es
  build (List.range n) (List.range a) (List.range (a + 4)) ps
    (n * a + 4 * ps.length + a + 4 * (j + 1) + 3)

private theorem target_yes_iff {n j : ℕ} {es : List (ℕ × ℕ)} (hn : j + 1 < n) (he : es.Nodup)
    (hes : ∀ e ∈ es, e.1 < e.2 ∧ e.2 < n) :
    WellFormed (target n j es) ∧ CliqueWidthFeasible (target n j es) ↔
      ∃ C : Finset (Fin n), C.card = j + 1 ∧
        ∀ u ∈ C, ∀ w ∈ C, u = w ∨ (u.val, w.val) ∈ es ∨ (w.val, u.val) ∈ es := by
  have hdiag (v : ℕ) (hv : v < n) : (v, v) ∈ related (List.range n) es :=
    mem_related.mpr (.inl ⟨hv, rfl⟩)
  rw [target, and_iff_right (build_wellFormed (List.ne_nil_of_mem (hdiag 0 (by omega))) _ _ _ _),
    build_feasible_iff (by ring) (by omega) hn
      (related_nodup List.nodup_range he fun e h => (hes e h).1) ?_ hdiag]
  · simp only [mem_related, Fin.is_lt, true_and, Fin.val_inj]
  · rintro ⟨u, w⟩ hp
    rcases mem_related.mp hp with ⟨h, h'⟩ | h | h
    · exact ⟨h, h' ▸ h⟩
    · exact ⟨(hes _ h).1.trans (hes _ h).2, (hes _ h).2⟩
    · exact ⟨(hes _ h).2, (hes _ h).1.trans (hes _ h).2⟩

/-! ### Polynomial time -/

section PolynomialTime

variable {α β γ : Type} [MetaMathlibExt.BitstringEncoding α] [MetaMathlibExt.BitstringEncoding β]
  [MetaMathlibExt.BitstringEncoding γ]

private theorem polyNot {p : α → Bool} (hp : PolyRaw p) : PolyRaw fun a => !p a :=
  hp.boolOp (fun b _ => !b) hp

private theorem polyEq {f g : α → ℕ} (hf : PolyRaw f) (hg : PolyRaw g) :
    PolyRaw fun a => decide (f a = g a) := (hf.pair hg).comp PolyRaw.natEq

private theorem polyEqPair [DecidableEq β] [DecidableEq γ]
    (hβ : PolyRaw fun p : β × β => decide (p.1 = p.2))
    (hγ : PolyRaw fun p : γ × γ => decide (p.1 = p.2)) :
    PolyRaw fun p : (β × γ) × (β × γ) => decide (p.1 = p.2) := by
  have h₁ := PolyRaw.fst (α := β × γ) (β := β × γ)
  have h₂ := PolyRaw.snd (α := β × γ) (β := β × γ)
  refine ((((h₁.comp PolyRaw.fst).pair (h₂.comp PolyRaw.fst)).comp hβ).boolOp and
    (((h₁.comp PolyRaw.snd).pair (h₂.comp PolyRaw.snd)).comp hγ)).congr fun p => ?_
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq, decide_eq_true_eq, Prod.ext_iff]

private theorem polyEqCode : PolyRaw fun p : Code × Code => decide (p.1 = p.2) :=
  polyEqPair PolyRaw.natEq (polyEqPair PolyRaw.natEq (polyEqPair PolyRaw.natEq PolyRaw.natEq))

private theorem polyProduct {l : α → List β} {m : α → List γ} (hl : PolyRaw l) (hm : PolyRaw m) :
    PolyRaw fun a => l a ×ˢ m a :=
  PolyRaw.listFlatMap (f := fun a b => (m a).map (Prod.mk b)) hl
    (PolyRaw.listMap (h := fun q : α × β => m q.1) (f := fun q c => (q.2, c))
      (PolyRaw.fst.comp hm) ((PolyRaw.fst.comp PolyRaw.snd).pair PolyRaw.snd))

private theorem polyCodes {ns is js : α → List ℕ} {ps : α → List (ℕ × ℕ)} (hn : PolyRaw ns)
    (hi : PolyRaw is) (hj : PolyRaw js) (hp : PolyRaw ps) :
    PolyRaw fun a => codes (ns a) (is a) (js a) (ps a) := by
  have row {l : α → List ℕ} (hl : PolyRaw l) (t : ℕ) :
      PolyRaw fun a => (ns a ×ˢ l a).map fun p => ((t, p.1, 0, p.2) : Code) :=
    PolyRaw.listMap (f := fun _ p => ((t, p.1, 0, p.2) : Code)) (polyProduct hn hl)
      ((PolyRaw.const t).pair ((PolyRaw.snd.comp PolyRaw.fst).pair ((PolyRaw.const 0).pair
        (PolyRaw.snd.comp PolyRaw.snd))))
  have pairs : PolyRaw fun a => (ps a ×ˢ [0, 1, 2, 3]).map fun p =>
      ((1, p.1.1, p.1.2, p.2) : Code) := by
    have hq := PolyRaw.snd (α := α) (β := (ℕ × ℕ) × ℕ) |>.comp PolyRaw.fst
    exact PolyRaw.listMap (f := fun _ p => ((1, p.1.1, p.1.2, p.2) : Code))
      (polyProduct hp (PolyRaw.const _)) ((PolyRaw.const 1).pair ((hq.comp PolyRaw.fst).pair
        ((hq.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.snd))))
  have last : PolyRaw fun a => (is a).map fun i => ((3, 0, 0, i) : Code) :=
    PolyRaw.listMap (f := fun _ i => ((3, 0, 0, i) : Code)) hi
      ((PolyRaw.const 3).pair ((PolyRaw.const 0).pair ((PolyRaw.const 0).pair PolyRaw.snd)))
  exact (row hi 0).append (pairs.append ((row hj 2).append last))

private theorem polyCrossTest {c d : α → Code} (hc : PolyRaw c) (hd : PolyRaw d) :
    PolyRaw fun a => crossTest (c a) (d a) := by
  have c₂ := (hc.comp PolyRaw.snd).comp PolyRaw.fst
  have c₃ := ((hc.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have d₁ := hd.comp PolyRaw.fst
  have d₂ := (hd.comp PolyRaw.snd).comp PolyRaw.fst
  exact (polyEq (hc.comp PolyRaw.fst) (PolyRaw.const 0)).ite
    ((polyEq d₁ (PolyRaw.const 2)).boolOp and (polyEq c₂ d₂))
    ((polyEq d₁ (PolyRaw.const 3)).boolOp or ((polyEq d₂ c₂).boolOp or (polyEq d₂ c₃)))

private theorem polyCodeTest {c d : α → Code} (hc : PolyRaw c) (hd : PolyRaw d) :
    PolyRaw fun a => codeTest (c a) (d a) := by
  have low {x : α → Code} (hx : PolyRaw x) : PolyRaw fun a => decide ((x a).1 < 2) :=
    ((hx.comp PolyRaw.fst).pair (PolyRaw.const 2)).comp PolyRaw.natLt
  have ne := polyNot ((hc.pair hd).comp polyEqCode)
  exact (low hc).ite ((low hd).ite ne (polyCrossTest hc hd))
    ((low hd).ite (polyCrossTest hd hc) ne)

private theorem polyPlaceTest {p q : α → Place} (hp : PolyRaw p) (hq : PolyRaw q) :
    PolyRaw fun a => placeTest (p a) (q a) := by
  have p₁ := hp.comp PolyRaw.fst
  have p₂ := (hp.comp PolyRaw.snd).comp PolyRaw.fst
  have p₃ := (hp.comp PolyRaw.snd).comp PolyRaw.snd
  have q₁ := hq.comp PolyRaw.fst
  have three := polyEq ((hq.comp PolyRaw.snd).comp PolyRaw.snd) (PolyRaw.const 3)
  have same := polyEqPair polyEqCode (polyEqPair polyEqCode PolyRaw.natEq)
  exact (polyEq p₃ (PolyRaw.const 3)).ite
    ((polyNot three).boolOp and ((q₁.pair p₁).comp polyEqCode))
    (three.ite ((p₁.pair q₁).comp polyEqCode)
      (((hq.pair (p₂.pair (p₁.pair p₃))).comp same).boolOp and (polyCodeTest p₁ p₂)))

private theorem polyBuild {ns is js : α → List ℕ} {ps : α → List (ℕ × ℕ)} {t : α → ℕ}
    (hn : PolyRaw ns) (hi : PolyRaw is) (hj : PolyRaw js) (hp : PolyRaw ps) (ht : PolyRaw t) :
    PolyRaw fun a => build (ns a) (is a) (js a) (ps a) (t a) := by
  have hc := polyCodes hn hi hj hp
  have hu : PolyRaw fun a => places (codes (ns a) (is a) (js a) (ps a)) :=
    (PolyRaw.listMap (f := fun _ c => ((c, c, 3) : Place)) hc
      (PolyRaw.snd.pair (PolyRaw.snd.pair (PolyRaw.const 3)))).append
      (polyProduct hc (polyProduct hc (PolyRaw.const _)))
  have hz := hu.comp PolyRaw.zipIdx
  have l := PolyRaw.snd (α := α) (β := (Place × ℕ) × Place × ℕ) |>.comp PolyRaw.fst
  have r := PolyRaw.snd (α := α) (β := (Place × ℕ) × Place × ℕ) |>.comp PolyRaw.snd
  have edge := (l.comp PolyRaw.snd).pair (r.comp PolyRaw.snd)
  have edges : PolyRaw fun a => edgesOf (places (codes (ns a) (is a) (js a) (ps a))) placeTest :=
    PolyRaw.listFlatMap (f := fun _ (p : (Place × ℕ) × Place × ℕ) =>
      if decide (p.1.2 < p.2.2) && placeTest p.1.1 p.2.1 then [(p.1.2, p.2.2)] else [])
      (polyProduct hz hz)
      (((edge.comp PolyRaw.natLt).boolOp and (polyPlaceTest (l.comp PolyRaw.fst)
        (r.comp PolyRaw.fst))).ite edge.singleton PolyRaw.nil)
  exact (hu.comp PolyRaw.length).pair (edges.pair ht)

private theorem polyTarget {n j : α → ℕ} {es : α → List (ℕ × ℕ)} (hn : PolyRaw n) (hj : PolyRaw j)
    (he : PolyRaw es) (q : Polynomial ℕ) (hnq : ∀ x, n x ≤ q.eval (bitEncode x).length)
    (hjq : ∀ x, j x ≤ q.eval (bitEncode x).length) :
    PolyRaw fun x => target (n x) (j x) (es x) := by
  have ha : PolyRaw fun x => 4 * (j x * (j x + 2)) :=
    (PolyRaw.const 4).natMul (hj.natMul (hj.natAdd (PolyRaw.const 2)))
  let q' := Polynomial.C 4 * (q * (q + Polynomial.C 2))
  have haq (x : α) : 4 * (j x * (j x + 2)) ≤ q'.eval (bitEncode x).length := by
    simp only [q', Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul (hjq x) (Nat.add_le_add_right (hjq x) 2))
  have hns := hn.range q hnq
  have hps : PolyRaw fun x => related (List.range (n x)) (es x) :=
    (PolyRaw.listMap (f := fun _ v => (v, v)) hns (PolyRaw.snd.pair PolyRaw.snd)).append
      (he.append (PolyRaw.listMap (f := fun _ e => Prod.swap e) he
        ((PolyRaw.snd.comp PolyRaw.snd).pair (PolyRaw.snd.comp PolyRaw.fst))))
  have four {f : α → ℕ} (hf : PolyRaw f) := (PolyRaw.const (α := α) 4).natMul hf
  exact polyBuild hns (ha.range q' haq)
    ((ha.natAdd (PolyRaw.const 4)).range (q' + Polynomial.C 4) fun x => by
      rw [Polynomial.eval_add, Polynomial.eval_C]
      exact Nat.add_le_add_right (haq x) 4) hps
    ((((hn.natMul ha).natAdd (four (hps.comp PolyRaw.length))).natAdd ha).natAdd
      (four (hj.natAdd (PolyRaw.const 1))) |>.natAdd (PolyRaw.const 3))

end PolynomialTime

/-! ### The reduction from CLIQUE -/

-- A bit string, whose length bounds the numbers after it, and the four fields of `cliqueToDensest`:
-- the number of vertices, the edges, the clique size and a number that is not needed here.
private abbrev Fields := List Bool × ℕ × List (ℕ × ℕ) × ℕ × ℕ

-- The clique size is at most the number of vertices, and that is at most the length.
private def fits (p : Fields) : Bool :=
  !decide (p.1.length < p.2.1) && !decide (p.2.1 < p.2.2.2.1)

private theorem fits_iff {p : Fields} :
    fits p = true ↔ p.2.1 ≤ p.1.length ∧ p.2.2.2.1 ≤ p.2.1 := by
  simp [fits]

-- Two more vertices keep the clique size, raised to one if it is zero, below the number of
-- vertices. The inner tests bound both numbers on every input, not only on those that fit.
private def transform (p : Fields) : CliqueWidthInstance :=
  if fits p then target (if fits p then p.2.1 + 2 else 0) (if fits p then p.2.2.2.1 - 1 else 0)
    p.2.2.1 else (0, [], 0)

private theorem polyTransform : PolyRaw transform := by
  have hx : PolyRaw fun p : Fields => p.1.length := PolyRaw.fst.comp PolyRaw.length
  have hn : PolyRaw fun p : Fields => p.2.1 := PolyRaw.snd.comp PolyRaw.fst
  have he : PolyRaw fun p : Fields => p.2.2.1 := (PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.fst
  have hk : PolyRaw fun p : Fields => p.2.2.2.1 :=
    ((PolyRaw.snd.comp PolyRaw.snd).comp PolyRaw.snd).comp PolyRaw.fst
  have hf : PolyRaw fits := (polyNot ((hx.pair hn).comp PolyRaw.natLt)).boolOp and
    (polyNot ((hn.pair hk).comp PolyRaw.natLt))
  have bound {p : Fields} (h : fits p = true) :
      p.2.1 ≤ (bitEncode p).length ∧ p.2.2.2.1 ≤ (bitEncode p).length := by
    have h₁ := fits_iff.mp h
    have h₂ := PolyRaw.length_le_encode_list p.1
    rw [PolyRaw.encode_prod, List.length_append, length_delimit]
    omega
  refine hf.ite (polyTarget (hf.ite (hn.natAdd (PolyRaw.const 2)) (PolyRaw.const 0))
    (hf.ite (hk.natSub (PolyRaw.const 1)) (PolyRaw.const 0)) he (Polynomial.X + Polynomial.C 2)
    (fun p => ?_) fun p => ?_) (PolyRaw.const _)
  all_goals
    rw [Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_C]
    split
    · next h =>
      have := bound h
      omega
    · exact Nat.zero_le _

-- Up to the two added vertices, the condition of `target_yes_iff` is the one of CLIQUE.
private theorem clique_iff {n k : ℕ} {bits : List Bool} (hb : bits.length = (pairs n).length)
    (hk : k ≤ n) :
    (∃ s, (toGraph n bits).IsNClique k s) ↔ ∃ C : Finset (Fin (n + 2)), C.card = k - 1 + 1 ∧
      ∀ u ∈ C, ∀ w ∈ C, u = w ∨ (u.val, w.val) ∈ edgesOfBits n bits ∨
        (w.val, u.val) ∈ edgesOfBits n bits := by
  rw [exists_natClique_iff]
  by_cases h₁ : k ≤ 1
  · refine iff_of_true ⟨Finset.range k, fun v hv => (Finset.mem_range.mp hv).trans_le hk,
      Finset.card_range k, fun u hu v hv huv => ?_⟩ ⟨{0}, ?_, ?_⟩
    · have := Finset.mem_range.mp hv
      omega
    · rw [Finset.card_singleton]
      omega
    · intro u hu w hw
      rw [Finset.mem_singleton.mp hu, Finset.mem_singleton.mp hw]
      exact .inl rfl
  rw [show k - 1 + 1 = k by omega]
  constructor
  · rintro ⟨S, hS, hc, h⟩
    refine ⟨S.attachFin fun v hv => (hS v hv).trans (by omega), by rw [Finset.card_attachFin, hc],
      fun u hu w hw => ?_⟩
    rw [Finset.mem_attachFin] at hu hw
    rcases lt_trichotomy u.val w.val with hl | he | hl
    · exact .inr (.inl ((mem_edges hb hl (hS _ hw)).mpr (h _ hu _ hw hl)))
    · exact .inl (Fin.ext he)
    · exact .inr (.inr ((mem_edges hb hl (hS _ hu)).mpr (h _ hw _ hu hl)))
  · rintro ⟨C, hc, h⟩
    have small {u : Fin (n + 2)} (hu : u ∈ C) : u.val < n := by
      obtain ⟨w, hw, hne⟩ := C.exists_mem_ne (by omega) u
      rcases h u hu w hw with he | he | he
      · exact (hne he.symm).elim
      · exact (edge_increasing he).1.trans (edge_increasing he).2
      · exact (edge_increasing he).2
    refine ⟨C.map Fin.valEmbedding, ?_, by rw [Finset.card_map, hc], ?_⟩
    · intro v hv
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      exact small hu
    · intro v hv v' hv' hl
      obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
      obtain ⟨w, hw, rfl⟩ := Finset.mem_map.mp hv'
      rcases h u hu w hw with rfl | he | he
      · exact (lt_irrefl _ hl).elim
      · exact (mem_edges hb hl (small hw)).mp he
      · exact (hl.not_gt (edge_increasing he).1).elim

private theorem transform_correct {x bits : List Bool} {n k : ℕ}
    (hb : bits.length = (pairs n).length) (hn : n ≤ x.length) (m : ℕ) :
    cliqueWidthDec (bitEncode (transform (x, n, edgesOfBits n bits, k, m))) = true ↔
      ∃ s, (toGraph n bits).IsNClique k s := by
  simp only [cliqueWidthDec, bitDecode_bitEncode, decide_eq_true_eq, transform]
  by_cases hk : k ≤ n
  · have hf : fits (x, n, edgesOfBits n bits, k, m) = true := fits_iff.mpr ⟨hn, hk⟩
    simp only [hf, ite_true]
    rw [clique_iff hb hk, target_yes_iff (by omega)
      ((pairs_nodup n).sublist (edges_sublist n bits)) fun e he => ?_]
    exact ⟨(edge_increasing he).1, (edge_increasing he).2.trans (by omega)⟩
  · rw [ite_eq_right (mt (fun h => (fits_iff.mp h).2) hk)]
    refine iff_of_false (fun h => absurd h.1.1 (lt_irrefl 0)) ?_
    rintro ⟨s, hs⟩
    have := s.card_le_univ
    rw [hs.card_eq, Fintype.card_fin] at this
    exact hk this

open Cslib.Complexity.DensestKSubgraph.Internal.CliqueReduction (isPolyTime_cliqueToDensest)
open Cslib.Complexity.PolynomialEncoding.FrameLoop (polyIte polyIsEmpty)
open Cslib.Complexity.PolynomialEncoding.StreamScan (polyAppend polyDelimit)
open MetaMathlibExt.Complexity.KeyTheorems.PHCollapse (polyConst polyEncode)

private theorem cliqueDec_polyManyOneRed_cliqueWidthDec :
    Cslib.Complexity.PolyManyOneRed cliqueDec cliqueWidthDec := by
  obtain ⟨F, hF, hFe⟩ := polyTransform
  refine ⟨fun x => if (cliqueToDensest x).isEmpty then []
      else F (delimit (bitEncode x) ++ cliqueToDensest x),
    polyIte (isPolyTime_cliqueToDensest.comp polyIsEmpty) (polyConst [])
      ((polyAppend (polyEncode.comp polyDelimit) isPolyTime_cliqueToDensest).comp hF), fun x => ?_⟩
  beta_reduce
  -- Inputs that encode no graph give the empty bit string, which encodes no instance.
  have reject (h : cliqueToDensest x = []) (hx : cliqueDec x = false) : cliqueDec x =
      cliqueWidthDec (if (cliqueToDensest x).isEmpty then []
        else F (delimit (bitEncode x) ++ cliqueToDensest x)) := by
    rw [hx, h]
    rfl
  cases hx : decodeKG x with
  | none => exact reject (by simp only [cliqueToDensest, hx]) (kgDec_of_decodeKG_eq_none hx)
  | some q =>
    obtain ⟨k, n, bits⟩ := q
    have hx' := decodeKG_eq_some_iff.mp hx
    by_cases hb : bits.length = (pairs n).length
    · have hn : n ≤ x.length := by
        rw [hx']
        simp only [encodeKG, List.length_append, List.length_cons, List.length_replicate]
        omega
      have he : cliqueToDensest x = bitEncode (n, edgesOfBits n bits, k, k.choose 2) := by
        simp only [cliqueToDensest, hx, ite_eq_left hb]
      have hne : (cliqueToDensest x).isEmpty = false := by
        rw [he, PolyRaw.encode_prod]
        cases bitEncode n <;> rfl
      rw [hne, he, ← PolyRaw.encode_pair, hFe]
      apply Bool.eq_iff_iff.mpr
      rw [ite_eq_right Bool.false_ne_true, transform_correct hb hn, hx']
      exact kgDec_encodeKG_eq_true.trans (and_iff_right hb)
    · refine reject (by simp only [cliqueToDensest, hx, ite_eq_right hb]) ?_
      rw [hx']
      exact Bool.eq_false_iff.mpr fun h => hb (kgDec_encodeKG_eq_true.mp h).1

/-- **SAT reduces to CLIQUE-WIDTH.** The reduction is polynomial-time and preserves the decision
on every bit string.

For the underlying NP-hardness result: Fellows, Rosamond, Rotics and Szeider (2009). -/
public theorem satDec_polyManyOneRed_cliqueWidth :
    Cslib.Complexity.PolyManyOneRed
      Cslib.CookLevin.satDec cliqueWidthDec :=
  satDec_polyManyOneRed_cliqueDec.trans cliqueDec_polyManyOneRed_cliqueWidthDec

end MetaMathlibExt.Complexity.NPComplete.CliqueWidth
